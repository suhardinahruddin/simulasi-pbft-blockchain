"""
Simulasi blockchain dengan PBFT (Castro & Liskov) yang ringan untuk laptop.

Satu proses, satu thread, tanpa server/Docker. Satu-satunya dependensi: cryptography.
    pip install cryptography
    python pbft_sim.py                 # skenario integritas & Byzantine
    python pbft_sim.py --bench         # ukur waktu/pesan/memori di laptop Anda
    python pbft_sim.py --all           # keduanya

Diimplementasikan : PRE-PREPARE, PREPARE, COMMIT, VIEW-CHANGE, NEW-VIEW, commit
                    certificate, pemangkasan log (checkpoint lokal), state transfer.
Disederhanakan    : satu blok per nomor urut (tanpa pipelining); checkpoint tidak
                    dipertukarkan lewat pesan CHECKPOINT karena tiap blok sudah punya
                    commit certificate; tanda tangan Ed25519 (paper asli memakai MAC
                    pada jalur normal); klien tunggal; jaringan disimulasikan di memori.
"""
import argparse
import copy
import hashlib
import heapq
import json
import platform
import random
import statistics
import time
import tracemalloc

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

ACCOUNTS = ["Andi", "Budi", "Citra", "Dewi", "Eka"]
TIMEOUT = 100.0          # ms waktu virtual; digandakan tiap eskalasi view change


# ---------------------------------------------------------------- dasar blockchain
def sha256(s):
    return hashlib.sha256(s.encode()).hexdigest()


def canon(o):
    return json.dumps(o, sort_keys=True, separators=(",", ":"))


_KEYS = {}


def keys(name):
    if name not in _KEYS:  # deterministik demi reproduksi; TIDAK aman untuk produksi
        sk = Ed25519PrivateKey.from_private_bytes(hashlib.sha256(name.encode()).digest())
        _KEYS[name] = (sk, sk.public_key())
    return _KEYS[name]


def sign(name, obj):
    return keys(name)[0].sign(canon(obj).encode()).hex()


def check(name, obj, sig):
    try:
        keys(name)[1].verify(bytes.fromhex(sig), canon(obj).encode())
        return True
    except (InvalidSignature, ValueError, TypeError):
        return False


def make_tx(s, r, amount, nonce):
    body = {"sender": s, "receiver": r, "amount": amount, "nonce": nonce}
    return dict(body, signature=sign(s, body))


def new_state():
    return {a: 1000 for a in ACCOUNTS}, {a: 0 for a in ACCOUNTS}


def apply_tx(tx, state):
    bal, non = state
    body = {k: tx.get(k) for k in ("sender", "receiver", "amount", "nonce")}
    s, r, amt = body["sender"], body["receiver"], body["amount"]
    if s not in bal or r not in bal or not check(s, body, tx.get("signature")):
        return False
    if body["nonce"] != non[s] + 1 or amt <= 0 or bal[s] < amt:
        return False
    bal[s] -= amt
    bal[r] += amt
    non[s] += 1
    return True


def merkle(txs):
    level = [sha256(canon(t)) for t in txs] or [sha256("")]
    while len(level) > 1:
        nxt = [sha256(level[i] + level[i + 1]) for i in range(0, len(level) - 1, 2)]
        level = nxt + ([level[-1]] if len(level) % 2 else [])
    return level[0]


def block_hash(b):
    return sha256(canon({k: b[k] for k in ("index", "prev_hash", "merkle_root", "proposer")}))


def make_block(index, prev, txs, proposer):
    b = {"index": index, "prev_hash": prev, "transactions": txs,
         "merkle_root": merkle(txs), "proposer": proposer, "cert": None}
    b["hash"] = block_hash(b)
    return b


GENESIS = make_block(0, "0" * 64, [], "GENESIS")


def quorum_of(n):
    f = (n - 1) // 3
    return f, (n + f) // 2 + 1        # = 2f+1 bila n = 3f+1


def valid_next(block, head, state):
    """Blok sah sebagai penerus head? Mengubah salinan state; kembalikan state baru/None."""
    try:
        if (block["index"] != head["index"] + 1 or block["prev_hash"] != head["hash"]
                or block["hash"] != block_hash(block)
                or block["merkle_root"] != merkle(block["transactions"])):
            return None
        st = (dict(state[0]), dict(state[1]))
        return st if all(apply_tx(t, st) for t in block["transactions"]) else None
    except (KeyError, TypeError):
        return None


def valid_cert(block, n):
    """Commit certificate: >= kuorum tanda tangan COMMIT atas (view, seq, digest)."""
    c = block.get("cert")
    if not c:
        return False
    good = 0
    for nid, sig in c["sigs"].items():
        if nid in {f"N{i}" for i in range(n)}:
            body = {"type": "COMMIT", "view": c["view"], "seq": block["index"],
                    "digest": block["hash"], "sender": nid}
            good += check(nid, body, sig)
    return good >= quorum_of(n)[1]


def verify_chain(chain, n):
    """Audit penuh dari genesis. Kembalikan None jika valid, atau pesan pelanggaran pertama."""
    if not chain or chain[0] != GENESIS:
        return "genesis berbeda"
    state = new_state()
    for i in range(1, len(chain)):
        b = chain[i]
        if b["hash"] != block_hash(b):
            return f"blok #{i}: hash tidak cocok"
        if b["prev_hash"] != chain[i - 1]["hash"]:
            return f"blok #{i}: tautan prev_hash putus"
        state = valid_next(b, chain[i - 1], state)
        if state is None:
            return f"blok #{i}: merkle/transaksi tidak sah"
        if not valid_cert(b, n):
            return f"blok #{i}: commit certificate tidak sah"
    return None


# ---------------------------------------------------------------- replika PBFT
class Replica:
    def __init__(self, nid, net):
        self.id, self.net = nid, net
        self.chain = [copy.deepcopy(GENESIS)]
        self.state = new_state()
        self.view = 0
        self.target = 0          # view yang sedang dituju saat view change
        self.online = True
        self.behavior = "honest"  # honest | silent | wrong | equivocate | collude
        self.pp, self.prepares, self.commits, self.vcs = {}, {}, {}, {}
        self.sent_commit, self.prepared_proof = set(), {}
        self.mempool = []
        self.new_view_sent = set()
        self.checked = None      # cache validasi: (digest, hash head, state baru)

    @property
    def seq(self):
        return len(self.chain) - 1

    @property
    def changing(self):
        return self.target > self.view

    def primary(self, view):
        return self.net.ids[view % self.net.n]

    def signed(self, **body):
        body["sender"] = self.id
        return {"body": body, "sig": sign(self.id, body)}

    def authentic(self, m):
        return m["body"]["sender"] in self.net.idset and \
            check(m["body"]["sender"], m["body"], m["sig"])

    # -------- permintaan klien
    def on_request(self, txs):
        self.mempool = txs
        if self.online and self.id == self.primary(self.view) and not self.changing:
            self.propose()

    def build_block(self):
        st = (dict(self.state[0]), dict(self.state[1]))
        good = [t for t in self.mempool if apply_tx(t, st)]
        return make_block(self.seq + 1, self.chain[-1]["hash"], good, self.id)

    def preprepare_msg(self, view, block):
        return self.signed(type="PRE-PREPARE", view=view, seq=block["index"],
                           digest=block["hash"], block=block)

    def propose(self):
        if self.behavior == "silent":
            return
        block = self.build_block()
        if self.behavior == "equivocate":
            alt = make_block(block["index"], block["prev_hash"],
                             block["transactions"][:-1], self.id)
            others = [i for i in self.net.ids
                      if i != self.id and self.net.nodes[i].behavior != "collude"]
            half = (len(others) + 1) // 2
            colluders = [i for i in self.net.ids if self.net.nodes[i].behavior == "collude"]
            for b, group in ((block, others[:half]), (alt, others[half:])):
                self.net.multicast(self.id, self.preprepare_msg(self.view, b), group)
                for c in [self.id] + colluders:      # komplotan mendukung kedua versi
                    node = self.net.nodes[c]
                    for kind in ("PREPARE", "COMMIT"):
                        if kind == "PREPARE" and c == self.id:
                            continue
                        node.net.multicast(c, node.signed(type=kind, view=self.view,
                                           seq=b["index"], digest=b["hash"]), group)
            return
        m = self.preprepare_msg(self.view, block)
        self.accept_preprepare(m)
        self.net.multicast(self.id, m)

    # -------- jalur normal
    def receive(self, m):
        if not self.online or self.behavior in ("silent", "collude", "equivocate"):
            return
        if not self.authentic(m):
            self.net.rejected += 1
            return
        b = m["body"]
        kind = b["type"]
        if kind in ("PREPARE", "COMMIT"):
            if b["seq"] <= self.seq:
                return
            store = self.prepares if kind == "PREPARE" else self.commits
            store.setdefault((b["view"], b["seq"], b["digest"]), {}).setdefault(b["sender"], m)
        elif kind == "PRE-PREPARE":
            if b["sender"] != self.primary(b["view"]) or b["seq"] <= self.seq:
                return
            self.pp.setdefault((b["view"], b["seq"]), m)   # hanya usulan pertama
        elif kind == "VIEW-CHANGE":
            self.on_view_change(m)
            return
        elif kind == "NEW-VIEW":
            self.on_new_view(m)
            return
        self.progress()

    def accept_preprepare(self, m):
        b = m["body"]
        self.pp[(b["view"], b["seq"])] = m
        self.progress()

    def progress(self):
        """Evaluasi predikat prepared dan committed-local untuk nomor urut berikutnya."""
        if self.changing:
            return
        v, s = self.view, self.seq + 1
        m = self.pp.get((v, s))
        if not m:
            return
        blk, d = m["body"]["block"], m["body"]["digest"]
        if blk["hash"] != d:
            return
        # validasi blok (termasuk tanda tangan transaksi) cukup sekali, bukan per pesan
        if not self.checked or self.checked[:2] != (d, self.chain[-1]["hash"]):
            st = valid_next(blk, self.chain[-1], self.state)
            if st is None:
                return
            self.checked = (d, self.chain[-1]["hash"], st)
        st = self.checked[2]
        key = (v, s, d)
        mine = self.prepares.setdefault(key, {})
        if self.id != self.primary(v) and self.id not in mine:
            dd = sha256("ngawur" + self.id) if self.behavior == "wrong" else d
            msg = self.signed(type="PREPARE", view=v, seq=s, digest=dd)
            if self.behavior != "wrong":
                mine[self.id] = msg
            else:
                mine[self.id] = None
            self.net.multicast(self.id, msg)
        backups = {k: x for k, x in mine.items() if x and k != self.primary(v)}
        # prepared: PRE-PREPARE + (kuorum-1) PREPARE cocok dari backup (= 2f bila n=3f+1)
        if len(backups) >= self.net.q - 1 and (v, s) not in self.sent_commit:
            self.sent_commit.add((v, s))
            self.prepared_proof[s] = {"preprepare": m, "prepares": list(backups.values())[:self.net.q - 1]}
            dd = sha256("ngawur" + self.id) if self.behavior == "wrong" else d
            msg = self.signed(type="COMMIT", view=v, seq=s, digest=dd)
            if self.behavior != "wrong":
                self.commits.setdefault(key, {})[self.id] = msg
            self.net.multicast(self.id, msg)
        votes = self.commits.get(key, {})
        if (v, s) in self.sent_commit and len(votes) >= self.net.q:
            done = copy.deepcopy(blk)
            done["cert"] = {"view": v, "sigs": {k: x["sig"] for k, x in sorted(votes.items())}}
            self.execute(done, st)

    def execute(self, block, state):
        self.chain.append(block)
        self.state = state
        if self.net.gc:
            self.collect_garbage()
        self.progress()

    def collect_garbage(self):
        """Buang log pesan untuk nomor urut yang sudah punya commit certificate."""
        s = self.seq
        for store in (self.prepares, self.commits):
            for k in [k for k in store if k[1] <= s]:
                del store[k]
        for k in [k for k in self.pp if k[1] <= s]:
            del self.pp[k]
        self.prepared_proof = {k: x for k, x in self.prepared_proof.items() if k > s}
        self.sent_commit = {k for k in self.sent_commit if k[1] > s}
        self.vcs = {k: x for k, x in self.vcs.items() if k > self.view}

    # -------- state transfer (menyusul / pemulihan)
    def state_transfer(self):
        """Ambil blok dari peer; hanya terima blok ber-commit-certificate sah."""
        got = 0
        for p in self.net.ids:
            peer = self.net.nodes[p]
            if p == self.id or not peer.online or peer.seq <= self.seq:
                continue
            for blk in peer.chain[self.seq + 1:]:
                blk = json.loads(canon(blk))
                self.net.bytes += len(canon(blk))
                st = valid_next(blk, self.chain[-1], self.state)
                if st is None or not valid_cert(blk, self.net.n):
                    break
                self.chain.append(blk)
                self.state = st
                got += 1
            self.net.messages += 2
        if got:
            self.collect_garbage()
        return got

    # -------- view change
    def start_view_change(self, target):
        self.target = target
        s = self.seq + 1
        msg = self.signed(type="VIEW-CHANGE", view=target, last=self.seq,
                          head=self.chain[-1], prepared=self.prepared_proof.get(s))
        self.vcs.setdefault(target, {})[self.id] = msg
        self.net.multicast(self.id, msg)
        self.try_new_view(target)

    def valid_prepared(self, proof, seq):
        pm = proof["preprepare"]
        pb = pm["body"]
        if not (self.authentic(pm) and pb["type"] == "PRE-PREPARE" and pb["seq"] == seq and pb["sender"] == self.primary(pb["view"])
                and pb["digest"] == block_hash(pb["block"])):
            return False
        who = set()
        for m in proof["prepares"]:
            b = m["body"]
            if (self.authentic(m) and b["type"] == "PREPARE" and b["view"] == pb["view"]
                    and b["seq"] == seq and b["digest"] == pb["digest"]
                    and b["sender"] != pb["sender"]):
                who.add(b["sender"])
        return len(who) >= self.net.q - 1

    def valid_vc(self, m, view):
        b = m["body"]
        if not (self.authentic(m) and b["type"] == "VIEW-CHANGE" and b["view"] == view):
            return False
        if b["head"]["index"] != b["last"] or b["head"]["hash"] != block_hash(b["head"]):
            return False
        if b["last"] > 0 and not valid_cert(b["head"], self.net.n):
            return False
        return b["prepared"] is None or self.valid_prepared(b["prepared"], b["last"] + 1)

    def on_view_change(self, m):
        v = m["body"]["view"]
        if v <= self.view or not self.valid_vc(m, v):
            return
        self.vcs.setdefault(v, {})[m["body"]["sender"]] = m
        # f+1 node ingin pindah -> pasti ada yang jujur, ikut bergabung
        if len(self.vcs[v]) >= self.net.f + 1 and v > self.target:
            self.start_view_change(v)
        else:
            self.try_new_view(v)

    @staticmethod
    def choose(vcs):
        """Nomor urut berikut + blok yang WAJIB diusulkan ulang (jika ada yang prepared)."""
        h = max(m["body"]["last"] for m in vcs)
        proofs = [m["body"]["prepared"] for m in vcs
                  if m["body"]["last"] == h and m["body"]["prepared"]]
        if not proofs:
            return h, None
        best = max(proofs, key=lambda p: p["preprepare"]["body"]["view"])
        return h, best["preprepare"]["body"]["block"]

    def try_new_view(self, v):
        if (self.primary(v) != self.id or v in self.new_view_sent or self.target != v
                or len(self.vcs.get(v, {})) < self.net.q or self.behavior != "honest"):
            return
        vcs = list(self.vcs[v].values())[:self.net.q]
        h, must = self.choose(vcs)
        if h > self.seq:
            self.state_transfer()
        if h != self.seq:
            return
        self.new_view_sent.add(v)
        block = must or self.build_block()
        pm = self.preprepare_msg(v, block)
        self.net.multicast(self.id, self.signed(type="NEW-VIEW", view=v, vcs=vcs, preprepare=pm))
        self.view = v
        self.net.view_changes.add(v)
        self.accept_preprepare(pm)

    def on_new_view(self, m):
        b = m["body"]
        v = b["view"]
        if v <= self.view or v < self.target or b["sender"] != self.primary(v):
            return
        valid = {x["body"]["sender"]: x for x in b["vcs"] if self.valid_vc(x, v)}
        pm = b["preprepare"]
        if (len(valid) < self.net.q or not self.authentic(pm)
                or pm["body"]["type"] != "PRE-PREPARE"):
            return
        h, must = self.choose(list(valid.values()))
        p = pm["body"]
        if p["view"] != v or p["seq"] != h + 1 or p["sender"] != b["sender"]:
            return
        if must and p["digest"] != must["hash"]:
            return                      # primary baru mencoba mengganti blok yang sudah prepared
        if h > self.seq:
            self.state_transfer()
        self.view = self.target = v
        self.pp[(v, p["seq"])] = pm
        self.progress()

    def on_timeout(self):
        """Kembalikan True bila perlu menjadwalkan timeout berikutnya."""
        if self.state_transfer():
            return False
        if not self.changing:
            self.start_view_change(self.view + 1)
        elif len(self.vcs.get(self.target, {})) >= self.net.q:
            self.start_view_change(self.target + 1)   # primary calon juga gagal
        else:
            self.net.multicast(self.id, self.vcs[self.target][self.id])  # kirim ulang
        return True


# ---------------------------------------------------------------- jaringan (event queue)
class Network:
    def __init__(self, n=10, seed=1, gc=True):
        self.n = n
        self.f, self.q = quorum_of(n)
        self.ids = [f"N{i}" for i in range(n)]
        self.idset = set(self.ids)
        self.nodes = {i: Replica(i, self) for i in self.ids}
        self.rng = random.Random(seed)
        self.gc = gc
        self.queue, self.counter, self.now = [], 0, 0.0
        self.messages = self.bytes = self.rejected = 0
        self.by_type, self.view_changes = {}, set()
        self.nonce = {a: 0 for a in ACCOUNTS}

    def push(self, at, item):
        self.counter += 1
        heapq.heappush(self.queue, (at, self.counter, item))

    def multicast(self, src, msg, to=None):
        if not self.nodes[src].online:
            return
        wire = canon(msg)                     # serialisasi nyata, seperti lewat soket
        kind = msg["body"]["type"]
        for dst in (to if to is not None else self.ids):
            if dst == src:
                continue
            self.messages += 1
            self.bytes += len(wire)
            self.by_type[kind] = self.by_type.get(kind, 0) + 1
            self.push(self.now + self.rng.uniform(1, 5), ("msg", dst, wire))

    def random_txs(self, k=3):
        """Transaksi sah acak. Nonce mengikuti state replika dengan rantai terpanjang."""
        ref = max(self.nodes.values(), key=lambda r: r.seq)
        non = dict(ref.state[1])
        out = []
        for _ in range(k):
            s, r = self.rng.sample(ACCOUNTS, 2)
            non[s] += 1
            out.append(make_tx(s, r, 1, non[s]))
        return out

    def honest(self):
        return [r for r in self.nodes.values() if r.online and r.behavior == "honest"]

    def run_round(self, txs=None, max_timeouts=5):
        """Satu permintaan klien sampai semua node jujur-online mengeksekusi, atau menyerah."""
        txs = txs or self.random_txs()
        target = max(r.seq for r in self.nodes.values()) + 1
        start = self.now
        self.queue = []
        for r in self.honest():
            if r.seq + 1 < target:
                r.state_transfer()
            r.mempool = txs
            self.push(self.now + TIMEOUT, ("timeout", r.id, 1))
        for nid in self.ids:
            self.nodes[nid].on_request(txs)
        while self.queue:
            if all(r.seq >= target for r in self.honest()):
                break
            self.now, _, item = heapq.heappop(self.queue)
            if item[0] == "msg":
                self.nodes[item[1]].receive(json.loads(item[2]))
            else:
                _, nid, k = item
                r = self.nodes[nid]
                if r.seq < target and k <= max_timeouts:
                    r.on_timeout()
                    if r.seq < target:
                        self.push(self.now + TIMEOUT * 2 ** k, ("timeout", nid, k + 1))
        self.queue = []
        done = [r for r in self.honest() if r.seq >= target]
        return {"ok": len(done) == len(self.honest()), "committed": len(done),
                "honest": len(self.honest()), "virtual_ms": self.now - start}

    def forks(self):
        """Jumlah tinggi blok di mana dua node jujur menyimpan hash berbeda (harus 0)."""
        hs = self.honest()
        return sum(len({r.chain[i]["hash"] for r in hs if i <= r.seq}) > 1
                   for i in range(1, max(r.seq for r in hs) + 1))


# ---------------------------------------------------------------- skenario
def report(net, name, res, extra=""):
    heads = sorted({(r.seq, r.chain[-1]["hash"][:10]) for r in net.honest()})
    print(f"  hasil : {res['committed']}/{res['honest']} node jujur commit | view="
          f"{sorted({r.view for r in net.honest()})} | fork={net.forks()} | "
          f"waktu virtual={res['virtual_ms']:.0f} ms")
    print(f"  head  : {heads} {extra}")


def fresh(blocks=3, n=10):
    net = Network(n)
    for _ in range(blocks):
        assert net.run_round()["ok"]
    return net


def tamper_hash(r, i):
    r.chain[i]["hash"] = sha256("palsu")


def scenarios():
    print("=" * 74 + "\nSKENARIO PBFT: n=10, f=3, kuorum=7\n" + "=" * 74)

    print("\n[S1] Kondisi normal, termasuk satu transaksi tidak sah")
    net = fresh(3)
    txs = net.random_txs() + [make_tx("Andi", "Budi", 10 ** 6, 999)]
    before = (net.messages, dict(net.by_type))
    res = net.run_round(txs)
    assert res["ok"] and len(net.nodes["N0"].chain[-1]["transactions"]) == 3
    report(net, "S1", res, "(tx tidak sah tidak masuk blok)")
    delta = {k: v - before[1].get(k, 0) for k, v in net.by_type.items() if v - before[1].get(k, 0)}
    print(f"  pesan terkirim sampai semua commit: {delta}")

    print("\n[S2] Hash blok #2 pada N4 diubah di penyimpanan")
    tamper_hash(net.nodes["N4"], 2)
    res = net.run_round()
    print(f"  setelah blok baru, N4 ikut commit: {net.nodes['N4'].seq == net.nodes['N0'].seq}"
          " (PBFT sendiri TIDAK mengaudit blok lama)")
    audit = {p: verify_chain(json.loads(canon(net.nodes['N4'].chain)), 10)
             for p in net.ids if p != "N4"}
    print(f"  audit peer: {sum(v is not None for v in audit.values())}/9 mendeteksi -> {audit['N0']}")
    assert all(audit.values())
    r = net.nodes["N4"]
    bad = 2
    dropped = len(r.chain) - bad
    r.chain = r.chain[:bad]
    r.state = new_state()
    for i in range(1, bad):
        r.state = valid_next(r.chain[i], r.chain[i - 1], r.state)
    got = r.state_transfer()
    print(f"  pemulihan: buang {dropped} blok, unduh {got} blok, audit={verify_chain(r.chain, 10) or 'VALID'}")
    assert verify_chain(r.chain, 10) is None and net.forks() == 0

    print("\n[S3] Penyerang menghitung ulang seluruh hash pada N4")
    net = fresh(3)
    r = net.nodes["N4"]
    r.chain[2]["transactions"] = r.chain[2]["transactions"][:-1]
    for i in range(2, len(r.chain)):
        b = r.chain[i]
        b["prev_hash"] = r.chain[i - 1]["hash"]
        b["merkle_root"] = merkle(b["transactions"])
        b["hash"] = block_hash(b)
    why = verify_chain(r.chain, 10)
    # blok sesudah #2 bisa gugur karena nonce; yang utama: blok #2 ditolak certificate-nya
    print(f"  audit: {why}")
    assert why == "blok #2: commit certificate tidak sah"

    print("\n[S4] Primary N0 diam (crash/Byzantine) -> view change")
    net = fresh(0)
    net.nodes["N0"].behavior = "silent"
    res = net.run_round()
    assert res["ok"] and net.forks() == 0
    report(net, "S4", res)
    print(f"  pesan view change: VIEW-CHANGE={net.by_type.get('VIEW-CHANGE')}, "
          f"NEW-VIEW={net.by_type.get('NEW-VIEW')}")

    print("\n[S5] Primary N0 mengirim dua blok berbeda (equivocation), 1 node Byzantine")
    net = fresh(0)
    net.nodes["N0"].behavior = "equivocate"
    res = net.run_round()
    assert res["ok"] and net.forks() == 0
    report(net, "S5", res)

    print("\n[S6] 3 backup Byzantine (digest ngawur) = batas f")
    net = fresh(0)
    for i in ("N3", "N5", "N8"):
        net.nodes[i].behavior = "wrong"
    res = net.run_round()
    assert res["ok"] and net.forks() == 0
    report(net, "S6", res)

    print("\n[S7] 4 node diam (> f): liveness hilang, tetapi tidak boleh fork")
    net = fresh(2)
    for i in ("N6", "N7", "N8", "N9"):
        net.nodes[i].behavior = "silent"
    res = net.run_round()
    assert not res["ok"] and res["committed"] == 0 and net.forks() == 0
    report(net, "S7", res)

    print("\n[S8] N9 offline 3 blok lalu bergabung lagi (state transfer)")
    net = fresh(1)
    net.nodes["N9"].online = False
    for _ in range(3):
        assert net.run_round()["ok"]
    net.nodes["N9"].online = True
    got = net.nodes["N9"].state_transfer()
    res = net.run_round()
    assert got == 3 and res["ok"] and net.forks() == 0
    report(net, "S8", res, f"(N9 mengunduh {got} blok)")

    for k, colluders in ((3, ["N1", "N2"]), (4, ["N1", "N2", "N3"])):
        print(f"\n[S9-{k}] Primary equivocate + {k-1} komplotan = {k} node Byzantine")
        net = fresh(0)
        net.nodes["N0"].behavior = "equivocate"
        for c in colluders:
            net.nodes[c].behavior = "collude"
        res = net.run_round()
        report(net, "S9", res)
        if k <= net.f:
            assert net.forks() == 0 and res["ok"]
        else:
            assert net.forks() == 1
            print("  >> PELANGGARAN SAFETY: Byzantine melebihi f, dua kelompok commit blok berbeda")

    print("\n[S10] Pesan palsu: N4 memalsukan COMMIT atas nama N0")
    net = fresh(1)
    fake = net.nodes["N4"].signed(type="COMMIT", view=0, seq=2, digest="x")
    fake["body"]["sender"] = "N0"
    net.nodes["N1"].receive(fake)
    print(f"  ditolak karena tanda tangan: {net.rejected == 1}")
    assert net.rejected == 1
    print("\nSemua assert skenario lulus.")


# ---------------------------------------------------------------- benchmark
def bench_pbft(n, blocks, gc=True, silent_primary=False):
    net = Network(n, gc=gc)
    txsets = []
    non = {a: 0 for a in ACCOUNTS}
    rng = random.Random(7)
    for _ in range(blocks):                    # transaksi dibuat di luar pengukuran
        txs = []
        for _ in range(3):
            s, r = rng.sample(ACCOUNTS, 2)
            non[s] += 1
            txs.append(make_tx(s, r, 1, non[s]))
        txsets.append(txs)
    if silent_primary:
        net.nodes["N0"].behavior = "silent"
    t, c = time.perf_counter(), time.process_time()
    for txs in txsets:
        assert net.run_round(txs)["ok"]
    return net, time.perf_counter() - t, time.process_time() - c


def bench_light(algo, n, blocks, bits=16):
    """Model MINIMAL jalur normal (tanpa view change/pemilihan leader) untuk perbandingan.
    Pekerjaan kripto dan validasi blok dilakukan sungguhan di setiap node."""
    ids = [f"N{i}" for i in range(n)]
    q = quorum_of(n)[1]
    states = {i: new_state() for i in ids}
    head, non, msgs = GENESIS, {a: 0 for a in ACCOUNTS}, 0
    rng = random.Random(7)
    sets = []
    for _ in range(blocks):
        txs = []
        for _ in range(3):
            s, r = rng.sample(ACCOUNTS, 2)
            non[s] += 1
            txs.append(make_tx(s, r, 1, non[s]))
        sets.append(txs)
    t = time.perf_counter()
    for h, txs in enumerate(sets, 1):
        leader = ids[h % n]
        blk = make_block(h, head["hash"], txs, leader)
        if algo == "PoW":
            nonce, limit = 0, 1 << (256 - bits)
            pre = blk["hash"].encode()
            while int.from_bytes(hashlib.sha256(pre + str(nonce).encode()).digest(), "big") >= limit:
                nonce += 1
        sig = sign(leader, {"h": blk["hash"]}) if algo in ("PoA", "Kuorum 1 fase") else None
        wire = canon(blk)
        nxt = {}
        for i in ids:
            b = json.loads(wire)
            if sig:
                assert check(leader, {"h": b["hash"]}, sig)
            if algo == "PoW":
                assert int(hashlib.sha256(pre + str(nonce).encode()).hexdigest(), 16) < limit
            nxt[i] = valid_next(b, head, states[i])
            assert nxt[i]
        msgs += n - 1
        if algo == "Kuorum 1 fase":
            votes = {i: sign(i, {"v": blk["hash"]}) for i in ids[:n]}
            for i in ids:                       # tiap node memverifikasi QC
                assert sum(check(k, {"v": blk["hash"]}, votes[k]) for k in ids[:q]) == q
            msgs += 2 * (n - 1)                 # vote -> leader, lalu QC -> semua
        if algo == "Raft":
            msgs += 2 * (n - 1)                 # ack + notifikasi commit, tanpa tanda tangan
        states, head = nxt, blk
    return time.perf_counter() - t, msgs


def benchmark(blocks=50, repeats=3):
    print("\n" + "=" * 74 + "\nBENCHMARK (satu proses, satu thread)\n" + "=" * 74)
    print(f"  mesin : {platform.processor() or platform.machine()} | Python {platform.python_version()}")
    k = keys("N0")
    m = b"x" * 200
    s = k[0].sign(m)
    for label, fn in (("sign", lambda: k[0].sign(m)), ("verify", lambda: k[1].verify(s, m))):
        t = time.perf_counter()
        for _ in range(3000):
            fn()
        print(f"  Ed25519 {label:<6}: {(time.perf_counter() - t) / 3000 * 1e6:.0f} us")
    t = time.perf_counter()
    for i in range(300_000):
        hashlib.sha256(b"x" * 70 + str(i).encode()).digest()
    rate = 300_000 / (time.perf_counter() - t)
    print(f"  SHA-256       : {rate/1e6:.2f} juta hash/detik")
    results = {"pbft": [], "alternatif": []}

    print(f"\n  A. PBFT, {blocks} blok x 3 tx, median dari {repeats} kali")
    print("   n  f  kuorum  pesan/blok  KB/blok  ms/blok  CPU ms/blok  total(s)  mem puncak MB")
    for n in (4, 7, 10, 13, 16, 25):
        runs = [bench_pbft(n, blocks) for _ in range(repeats)]
        wall = statistics.median(r[1] for r in runs)
        cpu = statistics.median(r[2] for r in runs)
        net = runs[0][0]
        tracemalloc.start()
        bench_pbft(n, blocks)
        peak = tracemalloc.get_traced_memory()[1] / 1e6
        tracemalloc.stop()
        row = {"n": n, "f": net.f, "q": net.q, "msg": net.messages / blocks,
               "kb": net.bytes / blocks / 1024, "ms": wall / blocks * 1000,
               "cpu": cpu / blocks * 1000, "total": wall, "mem": peak}
        results["pbft"].append(row)
        print(f"  {n:>2}  {net.f}  {net.q:>5}  {row['msg']:>10.0f}  {row['kb']:>7.1f}  {row['ms']:>7.1f}"
              f"  {row['cpu']:>11.1f}  {wall:>8.2f}  {peak:>10.2f}")

    print("\n  B. Efek pemangkasan log (n=10)")
    for b in (50, 200):
        for gc in (True, False):
            tracemalloc.start()
            bench_pbft(10, b, gc=gc)
            cur, peak = tracemalloc.get_traced_memory()
            tracemalloc.stop()
            results.setdefault("memori", []).append({"blok": b, "gc": gc, "mb": peak / 1e6})
            print(f"   {b:>3} blok, pangkas log={str(gc):<5}: puncak {peak/1e6:.2f} MB")

    print("\n  C. View change (n=10, primary N0 diam; 1 blok)")
    runs = [bench_pbft(10, 1, silent_primary=True) for _ in range(5)]
    net = runs[0][0]
    results["view_change"] = {"msg": net.messages, "kb": net.bytes / 1024,
                              "ms": statistics.median(r[1] for r in runs) * 1000}
    print(f"   pesan={net.messages}, data={net.bytes/1024:.0f} KB, "
          f"komputasi={results['view_change']['ms']:.0f} ms, jenis={net.by_type}")

    print(f"\n  D. Pembanding (n=10, {blocks} blok; model minimal jalur normal)")
    print("   algoritma          pesan/blok  ms/blok")
    for algo in ("Raft", "PoA", "Kuorum 1 fase", "PoW"):
        for bits in ((16, 20) if algo == "PoW" else (0,)):
            count = blocks if bits < 20 else 10
            runs = [bench_light(algo, 10, count, bits) for _ in range(repeats)]
            ms = statistics.median(r[0] for r in runs) / count * 1000
            name = f"PoW {bits} bit" if algo == "PoW" else algo
            results["alternatif"].append({"algo": name, "msg": runs[0][1] / count, "ms": ms})
            print(f"   {name:<18} {runs[0][1]/count:>10.0f}  {ms:>7.1f}")
    print(f"   PoW 24 bit (perkiraan dari hash rate): {2**24/rate:.0f} detik/blok rata-rata")
    results["pow24_s"] = 2 ** 24 / rate
    with open("benchmark_hasil.json", "w") as fh:
        json.dump(results, fh, indent=2)
    print("\n  Tersimpan: benchmark_hasil.json")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--bench", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--blocks", type=int, default=50)
    a = ap.parse_args()
    if not a.bench or a.all:
        scenarios()
    if a.bench or a.all:
        benchmark(a.blocks)
