"""
Simulasi jaringan blockchain 10 node: kondisi normal, manipulasi hash/data,
deteksi, konsensus kuorum, penolakan, pemulihan, dan evaluasi.

Model: jaringan permissioned dengan voting kuorum BFT yang DISEDERHANAKAN
(propose -> validasi -> vote bertanda tangan -> commit jika >= 7 dari 10).
Ini bukan implementasi PBFT/Tendermint penuh (tanpa view-change, satu fase vote).

Jalankan : python blockchain_sim.py
Kebutuhan: pip install cryptography matplotlib networkx
Keluaran : folder output/ (log, CSV, JSON, gambar PNG)
"""
import copy
import csv
import hashlib
import json
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import networkx as nx
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

N = 10
F = (N - 1) // 3          # 3 node Byzantine yang dapat ditoleransi
QUORUM = 2 * F + 1        # 7 suara
NODE_IDS = [f"N{i}" for i in range(N)]
CHAIN_ID = "sim-10node"
T0 = 1_700_000_000        # waktu logis agar hasil selalu sama (deterministik)
OUT = Path("output")


# ---------------------------------------------------------------- kriptografi
def sha256(data: str) -> str:
    return hashlib.sha256(data.encode()).hexdigest()


def canon(obj) -> str:
    """Serialisasi kanonik: data sama -> string sama -> hash sama."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"))


def keypair(name: str):
    # Kunci diturunkan dari nama HANYA agar simulasi reproducible. Tidak aman di dunia nyata.
    sk = Ed25519PrivateKey.from_private_bytes(hashlib.sha256(name.encode()).digest())
    return sk, sk.public_key()


ACCOUNTS = ["Andi", "Budi", "Citra", "Dewi", "Eka"]
ACC_KEYS = {a: keypair("acc:" + a) for a in ACCOUNTS}
NODE_KEYS = {n: keypair("node:" + n) for n in NODE_IDS}
INITIAL_BALANCE = {a: 1000 for a in ACCOUNTS}


def verify_sig(pk, sig_hex: str, msg: str) -> bool:
    try:
        pk.verify(bytes.fromhex(sig_hex), msg.encode())
        return True
    except (InvalidSignature, ValueError):
        return False


# ---------------------------------------------------------------- transaksi, blok
def tx_body(tx):
    return {k: tx[k] for k in ("sender", "receiver", "amount", "nonce")}


def make_tx(sender, receiver, amount, nonce, signer=None):
    tx = {"sender": sender, "receiver": receiver, "amount": amount, "nonce": nonce}
    sk = ACC_KEYS[signer or sender][0]
    tx["signature"] = sk.sign(canon(tx_body(tx)).encode()).hex()
    return tx


def apply_tx(tx, balances, nonces):
    """Validasi satu transaksi lalu ubah state. Mengembalikan pesan error atau None."""
    s, r, amt = tx["sender"], tx["receiver"], tx["amount"]
    if s not in ACC_KEYS or r not in ACC_KEYS:
        return "akun tidak dikenal"
    if not verify_sig(ACC_KEYS[s][1], tx["signature"], canon(tx_body(tx))):
        return "tanda tangan transaksi tidak valid"
    if tx["nonce"] != nonces[s] + 1:
        return f"nonce salah (replay/urutan): {tx['nonce']} != {nonces[s] + 1}"
    if amt <= 0 or balances[s] < amt:
        return f"saldo tidak cukup/jumlah tidak sah ({s}: {balances[s]}, kirim {amt})"
    balances[s] -= amt
    balances[r] += amt
    nonces[s] = tx["nonce"]
    return None


def merkle_root(txs) -> str:
    level = [sha256(canon(t)) for t in txs] or [sha256("")]
    while len(level) > 1:
        nxt = [sha256(level[i] + level[i + 1]) for i in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            nxt.append(level[-1])      # simpul ganjil dinaikkan apa adanya
        level = nxt
    return level[0]


def header_hash(b) -> str:
    return sha256(canon({k: b[k] for k in
                         ("index", "timestamp", "prev_hash", "merkle_root", "proposer")}))


def make_block(index, prev_hash, txs, proposer):
    b = {"index": index, "timestamp": T0 + index * 10, "prev_hash": prev_hash,
         "transactions": txs, "merkle_root": merkle_root(txs), "proposer": proposer,
         "votes": {}}                  # votes = quorum certificate (QC), di luar hash
    b["hash"] = header_hash(b)
    return b


GENESIS = make_block(0, "0" * 64, [], "GENESIS")   # diketahui semua node sejak awal


def vote_message(height, block_hash):
    return f"{CHAIN_ID}|{height}|{block_hash}"


def sign_vote(node_id, height, block_hash):
    return NODE_KEYS[node_id][0].sign(vote_message(height, block_hash).encode()).hex()


def count_valid_votes(block) -> int:
    msg = vote_message(block["index"], block["hash"])
    return sum(1 for nid, sig in block["votes"].items()
               if nid in NODE_KEYS and verify_sig(NODE_KEYS[nid][1], sig, msg))


def verify_chain(chain, check_qc=True):
    """Verifikasi penuh dari genesis. Mengembalikan daftar (index_blok, jenis, rincian)."""
    errors = []
    if not chain or canon(chain[0]) != canon(GENESIS):
        errors.append((0, "GENESIS", "genesis berbeda"))
    balances, nonces = dict(INITIAL_BALANCE), {a: 0 for a in ACCOUNTS}
    for i in range(1, len(chain)):
        b, prev = chain[i], chain[i - 1]
        if b["index"] != i:
            errors.append((i, "INDEX", "nomor urut salah"))
        calc = header_hash(b)
        if b["hash"] != calc:
            errors.append((i, "HASH", f"tersimpan {b['hash'][:12]} != hitung ulang {calc[:12]}"))
        if b["prev_hash"] != prev["hash"]:
            errors.append((i, "LINK", f"prev_hash {b['prev_hash'][:12]} != hash blok {i-1} {prev['hash'][:12]}"))
        if b["merkle_root"] != merkle_root(b["transactions"]):
            errors.append((i, "MERKLE", "isi transaksi tidak cocok dengan merkle root"))
        for k, tx in enumerate(b["transactions"]):
            err = apply_tx(tx, balances, nonces)
            if err:
                errors.append((i, "TX", f"tx#{k}: {err}"))
        if check_qc:
            v = count_valid_votes(b)
            if v < QUORUM:
                errors.append((i, "QC", f"hanya {v}/{N} tanda tangan sah (butuh {QUORUM})"))
    return errors


def replay(chain):
    balances, nonces = dict(INITIAL_BALANCE), {a: 0 for a in ACCOUNTS}
    for b in chain[1:]:
        for tx in b["transactions"]:
            apply_tx(tx, balances, nonces)
    return balances, nonces


# ---------------------------------------------------------------- node, jaringan
class Node:
    def __init__(self, nid):
        self.id = nid
        self.chain = [copy.deepcopy(GENESIS)]
        self.online = True
        self.distrusted = set()   # pengetahuan LOKAL tiap node, bukan global
        self.voted = {}           # aturan: maksimal satu vote per tinggi blok

    @property
    def head(self):
        return self.chain[-1]

    def validate_proposal(self, block):
        """Validasi blok usulan terhadap salinan lokal (tidak mengaudit ulang sejarah)."""
        if block["proposer"] in self.distrusted:
            return "proposer sedang dikarantina"
        if block["index"] != len(self.chain):
            return f"tinggi tidak cocok (usulan {block['index']}, lokal butuh {len(self.chain)})"
        if block["prev_hash"] != self.head["hash"]:
            return "prev_hash tidak menyambung ke head lokal"
        if block["hash"] != header_hash(block):
            return "hash blok salah"
        if block["merkle_root"] != merkle_root(block["transactions"]):
            return "merkle root salah"
        balances, nonces = replay(self.chain)
        for tx in block["transactions"]:
            err = apply_tx(tx, balances, nonces)
            if err:
                return err
        if self.voted.get(block["index"], block["hash"]) != block["hash"]:
            return "sudah memberi vote untuk blok lain pada tinggi ini"
        return None

    def vote(self, block):
        err = self.validate_proposal(block)
        if err:
            return None, err
        self.voted[block["index"]] = block["hash"]
        return sign_vote(self.id, block["index"], block["hash"]), None

    def accepts_chain(self, candidate):
        """Terima rantai dari luar hanya jika lolos verifikasi penuh, tidak lebih pendek,
        dan tidak menulis ulang blok final yang sudah dimiliki. Return alasan tolak/None."""
        errs = verify_chain(candidate)
        if errs:
            return f"blok #{errs[0][0]} {errs[0][1]}"
        if len(candidate) < len(self.chain):
            return "lebih pendek dari rantai lokal"
        if [b["hash"] for b in candidate[:len(self.chain)]] != [b["hash"] for b in self.chain]:
            return "bertentangan dengan blok final lokal"
        return None

    def accept_commit(self, block):
        if (block["index"] == len(self.chain) and block["prev_hash"] == self.head["hash"]
                and block["hash"] == header_hash(block)
                and count_valid_votes(block) >= QUORUM):
            self.chain.append(copy.deepcopy(block))
            return True
        return False


class Network:
    """Topologi: cincin + 5 jalur silang. Pesan disebarkan (gossip) lewat topologi ini."""

    def __init__(self):
        self.nodes = {n: Node(n) for n in NODE_IDS}
        self.graph = nx.Graph()
        self.graph.add_nodes_from(NODE_IDS)
        for i in range(N):
            self.graph.add_edge(NODE_IDS[i], NODE_IDS[(i + 1) % N])
        for i in range(N // 2):
            self.graph.add_edge(NODE_IDS[i], NODE_IDS[i + N // 2])
        self.messages = 0
        self.round = 0

    def reachable(self, src):
        up = [n for n in NODE_IDS if self.nodes[n].online]
        if src not in up:
            return set()
        return nx.node_connected_component(self.graph.subgraph(up), src)

    def propose_block(self, txs, verbose=True, say=print):
        height = max(len(n.chain) for n in self.nodes.values() if n.online)
        # proposer round-robin; yang offline / dikarantina mayoritas dilewati
        for _ in range(N):
            pid = NODE_IDS[self.round % N]
            self.round += 1
            suspected = sum(pid in n.distrusted for n in self.nodes.values())
            if self.nodes[pid].online and suspected < QUORUM:
                break
            # penyederhanaan pengganti timeout: >= 7 node akan menolak usulannya
            why = "offline" if not self.nodes[pid].online else f"dikarantina {suspected} node"
            say(f"  [giliran] {pid} dilewati ({why})")
        proposer = self.nodes[pid]
        # proposer menyaring transaksi tidak sah dari mempool
        balances, nonces = replay(proposer.chain)
        good = []
        for tx in txs:
            err = apply_tx(tx, balances, nonces)
            if err:
                say(f"  [mempool {pid}] DITOLAK {tx['sender']}->{tx['receiver']} {tx['amount']}: {err}")
            else:
                good.append(tx)
        block = make_block(len(proposer.chain), proposer.head["hash"], good, pid)
        peers = self.reachable(pid)
        say(f"  [propose] {pid} mengusulkan blok #{block['index']} ({len(good)} tx) hash={block['hash'][:12]}")
        votes, rejected = {}, {}
        for nid in NODE_IDS:
            if nid not in peers:
                rejected[nid] = "offline / tak terjangkau"
                continue
            self.messages += 2                       # proposal + balasan vote
            sig, err = self.nodes[nid].vote(block)
            if sig:
                votes[nid] = sig
            else:
                rejected[nid] = err
        # setiap penerima hanya menghitung vote dari node yang ia percaya
        trusted = {k: v for k, v in votes.items() if k not in proposer.distrusted}
        block["votes"] = trusted
        if verbose:
            say(f"  [vote]    setuju {len(trusted)}/{N}: {', '.join(trusted)}")
            for nid, why in rejected.items():
                say(f"            {nid} tidak ikut: {why}")
            for nid in set(votes) - set(trusted):
                say(f"            vote {nid} DIABAIKAN (dikarantina)")
        if len(trusted) < QUORUM:
            say(f"  [commit]  GAGAL: {len(trusted)} < kuorum {QUORUM}; blok tidak ditambahkan")
            return None
        done = []
        for nid in peers:
            self.messages += 1
            if self.nodes[nid].accept_commit(block):
                done.append(nid)
        say(f"  [commit]  BERHASIL ({len(trusted)} >= {QUORUM}); blok ditambahkan di {len(done)} node")
        return block

    def sync(self, nid, say=print, tamper_first_response=False):
        """Pulihkan/susulkan satu node: ambil blok dari peer dan VERIFIKASI sendiri."""
        node = self.nodes[nid]
        errs = verify_chain(node.chain)
        keep = min((e[0] for e in errs), default=len(node.chain))
        keep = max(keep, 1)
        if errs:
            say(f"  [{nid}] rantai lokal rusak mulai blok #{keep}; blok #{keep}..#{len(node.chain)-1} dibuang")
        node.chain = node.chain[:keep]
        if keep == 1:
            node.chain = [copy.deepcopy(GENESIS)]
        peers = [p for p in NODE_IDS if p != nid and p in self.reachable(nid)
                 and p not in node.distrusted]
        for attempt, p in enumerate(peers):
            self.messages += 2
            candidate = copy.deepcopy(self.nodes[p].chain)
            if tamper_first_response and attempt == 0:
                candidate[2]["transactions"][0]["amount"] = 999   # diubah saat transit
            why = node.accepts_chain(candidate)
            if why:
                say(f"  [{nid}] rantai dari {p} DITOLAK ({why})")
                continue
            got = len(candidate) - len(node.chain)
            node.chain = candidate
            say(f"  [{nid}] menerima {got} blok dari {p}; verifikasi penuh LULUS")
            return True
        say(f"  [{nid}] tidak ada peer dengan rantai valid")
        return False

    def audit(self, target, say=print):
        """Tiap peer meminta salinan rantai target dan memeriksanya sendiri."""
        reports = {}
        for nid in NODE_IDS:
            if nid == target or nid not in self.reachable(target):
                continue
            auditor = self.nodes[nid]
            self.messages += 2
            served = copy.deepcopy(getattr(self.nodes[target], "decoy", None)
                                   or self.nodes[target].chain)
            errs = verify_chain(served)
            h = min(len(served), len(auditor.chain))
            diff = [i for i in range(h) if canon({k: v for k, v in served[i].items() if k != "votes"})
                    != canon({k: v for k, v in auditor.chain[i].items() if k != "votes"})]
            bad = bool(errs or diff)
            reports[nid] = {"invalid": bad, "errors": errs, "diff": diff}
            if bad:
                auditor.distrusted.add(target)
            say(f"  [audit] {nid} memeriksa {target}: "
                f"{'TIDAK VALID' if bad else 'valid & konsisten'}"
                f" | error={sorted({(e[0], e[1]) for e in errs})} | blok berbeda={diff}")
        return reports

    def canonical(self):
        """Fork-choice: hanya rantai yang lolos verifikasi penuh; pilih yang terpanjang.
        Jumlah salinan hanya informasi pendukung, BUKAN penentu validitas."""
        valid = [n for n in self.nodes.values() if n.online and not verify_chain(n.chain)]
        if not valid:
            return None, {}
        best = max(valid, key=lambda n: len(n.chain))
        # dua rantai valid yang bertentangan = pelanggaran keamanan, harus dihentikan
        for n in valid:
            assert [b["hash"] for b in n.chain] == [b["hash"] for b in best.chain[:len(n.chain)]]
        tally = {}
        for n in self.nodes.values():
            tally.setdefault(n.head["hash"], []).append(n.id)
        return best.chain, tally


# ---------------------------------------------------------------- serangan
def attack_hash(node, idx):
    node.chain[idx]["hash"] = sha256("hash-palsu-penyerang")


def attack_data(node, idx):
    node.chain[idx]["transactions"][0]["amount"] = 900


def attack_rechain(node, idx):
    """Penyerang kuat: ubah data, tanda tangani ulang dengan kunci pengirim yang dicuri,
    lalu hitung ulang merkle root, hash, dan semua tautan sesudahnya."""
    tx = node.chain[idx]["transactions"][0]
    node.chain[idx]["transactions"][0] = make_tx(tx["sender"], tx["receiver"],
                                                 tx["amount"] + 5, tx["nonce"])
    for i in range(idx, len(node.chain)):
        b = node.chain[i]
        b["prev_hash"] = node.chain[i - 1]["hash"]
        b["merkle_root"] = merkle_root(b["transactions"])
        b["hash"] = header_hash(b)
        # penyerang hanya memegang kunci validator node ini
        b["votes"][node.id] = sign_vote(node.id, b["index"], b["hash"])


# ---------------------------------------------------------------- laporan, visual
LOG = []
SNAPSHOTS = []


def say(msg=""):
    print(msg)
    LOG.append(msg)


def title(text):
    say("\n" + "=" * 78 + f"\n{text}\n" + "=" * 78)


def snapshot(net, label, short):
    canonical, tally = net.canonical()
    rows = []
    for nid, n in net.nodes.items():
        errs = verify_chain(n.chain)
        flagged = sum(nid in m.distrusted for m in net.nodes.values() if m.id != nid)
        rows.append({
            "tahap": short, "node": nid, "online": n.online, "tinggi": len(n.chain) - 1,
            "hash_blok2": n.chain[2]["hash"][:12] if len(n.chain) > 2 else "-",
            "hitung_ulang_blok2": header_hash(n.chain[2])[:12] if len(n.chain) > 2 else "-",
            "head_hash": n.head["hash"][:12],
            "verifikasi": "VALID" if not errs else "TIDAK VALID",
            "error": "; ".join(sorted({f"#{e[0]} {e[1]}" for e in errs})) or "-",
            "dicurigai_oleh": flagged,
        })
    SNAPSHOTS.append({"label": label, "short": short, "rows": rows})
    say(f"\n  Status jaringan: {label}")
    say("  node online tinggi blok#2(simpan) blok#2(hitung) head         verifikasi  curiga  error")
    for r in rows:
        say(f"  {r['node']:<4} {'ya' if r['online'] else 'tidak':<6} {r['tinggi']:^6} "
            f"{r['hash_blok2']:<14} {r['hitung_ulang_blok2']:<14} {r['head_hash']:<12} "
            f"{r['verifikasi']:<11} {r['dicurigai_oleh']:^6}  {r['error']}")
    if canonical:
        say(f"  Rantai kanonik: tinggi {len(canonical)-1}, head {canonical[-1]['hash'][:12]}")
    say("  Sebaran head: " + ", ".join(f"{h[:12]} x{len(v)}" for h, v in tally.items()))


def plot_network(net):
    pos = nx.circular_layout(NODE_IDS)
    cols = 3
    rows = (len(SNAPSHOTS) + cols - 1) // cols
    fig, axes = plt.subplots(rows, cols, figsize=(13, 4.4 * rows))
    for ax in axes.flat:
        ax.axis("off")
    for ax, snap in zip(axes.flat, SNAPSHOTS):
        top = max(r["tinggi"] for r in snap["rows"])
        colors, labels = [], {}
        for r in snap["rows"]:
            if not r["online"]:
                c = "#bdbdbd"
            elif r["verifikasi"] != "VALID":
                c = "#f28b82" if r["dicurigai_oleh"] == 0 else "#d93025"
            elif r["tinggi"] < top:
                c = "#fdd663"
            else:
                c = "#81c995"
            colors.append(c)
            labels[r["node"]] = f"{r['node']}\nh{r['tinggi']}"
        quarantined = {r["node"] for r in snap["rows"] if r["dicurigai_oleh"] >= QUORUM}
        styles = ["dashed" if (u in quarantined or v in quarantined) else "solid"
                  for u, v in net.graph.edges]
        nx.draw_networkx_edges(net.graph, pos, ax=ax, style=styles, edge_color="#9e9e9e")
        nx.draw_networkx_nodes(net.graph, pos, ax=ax, node_color=colors, node_size=900,
                               edgecolors="black")
        nx.draw_networkx_labels(net.graph, pos, labels=labels, ax=ax, font_size=8)
        ax.set_title(snap["label"], fontsize=10)
        ax.margins(0.12)
    handles = [plt.Line2D([], [], marker="o", ls="", ms=11, color=c, label=t) for c, t in [
        ("#81c995", "valid & terbaru"), ("#fdd663", "valid, tertinggal"),
        ("#f28b82", "rusak, belum diketahui peer"), ("#d93025", "rusak, sudah terdeteksi"),
        ("#bdbdbd", "offline")]]
    fig.legend(handles=handles, loc="lower center", ncol=5, fontsize=9, frameon=False)
    fig.suptitle("Jaringan 10 node per tahap (garis putus-putus = node dikarantina)", fontsize=13)
    fig.tight_layout(rect=(0, 0.04, 1, 0.97))
    fig.savefig(OUT / "gambar1_jaringan.png", dpi=140)
    plt.close(fig)


def plot_chains(views):
    fig, axes = plt.subplots(len(views), 1, figsize=(12, 2.1 * len(views)))
    for ax, (label, chain) in zip(axes, views):
        errs = verify_chain(chain)
        for i, b in enumerate(chain):
            e = sorted({x[1] for x in errs if x[0] == i})
            x = i * 1.5
            ax.add_patch(plt.Rectangle((x, 0), 1.15, 1, fc="#f6aea9" if e else "#ceead6", ec="black"))
            ax.text(x + .575, .5, f"Blok #{i}\nprev {b['prev_hash'][:8]}\nhash {b['hash'][:8]}\n"
                    f"{','.join(e) if e else 'OK'}", ha="center", va="center", fontsize=8,
                    family="monospace")
            if i:
                broken = b["prev_hash"] != chain[i - 1]["hash"]
                ax.annotate("", xy=(x, .5), xytext=(x - .35, .5), arrowprops=dict(
                    arrowstyle="->", color="red" if broken else "black", lw=2 if broken else 1))
                if broken:
                    ax.text(x - .175, .62, "X", color="red", ha="center", fontweight="bold")
        ax.set_xlim(-.1, len(chain) * 1.5)
        ax.set_ylim(-.05, 1.05)
        ax.axis("off")
        ax.set_title(label, fontsize=10, loc="left")
    fig.tight_layout()
    fig.savefig(OUT / "gambar2_rantai.png", dpi=140)
    plt.close(fig)


# ---------------------------------------------------------------- skenario utama
def build_normal_network(log=say):
    net = Network()
    batches = [
        [make_tx("Andi", "Budi", 100, 1), make_tx("Citra", "Dewi", 50, 1)],
        [make_tx("Budi", "Eka", 70, 1), make_tx("Dewi", "Andi", 20, 1),
         make_tx("Eka", "Citra", 5000, 1),                       # saldo kurang
         make_tx("Andi", "Eka", 10, 2, signer="Budi")],          # tanda tangan palsu
        [make_tx("Andi", "Citra", 30, 2), make_tx("Eka", "Budi", 15, 1)],
    ]
    for k, txs in enumerate(batches):
        if k == 2:
            net.nodes["N9"].online = False
            log("\n  >> N9 offline sementara")
        log(f"\n  --- Ronde {k+1} ---")
        net.propose_block(txs, say=log)
    return net


def main():
    OUT.mkdir(exist_ok=True)
    quiet = lambda *_: None

    title("TAHAP 1: INISIALISASI JARINGAN")
    net = Network()
    say(f"  {N} node, {net.graph.number_of_edges()} koneksi, toleransi f={F}, kuorum={QUORUM}")
    for nid in NODE_IDS:
        say(f"  {nid} tetangga={sorted(net.graph.neighbors(nid))} genesis={GENESIS['hash'][:12]}")
    assert len({n.head["hash"] for n in net.nodes.values()}) == 1
    snapshot(net, "1. Inisialisasi", "T1")

    title("TAHAP 2: KONDISI NORMAL (transaksi, blok, validasi, sinkronisasi)")
    net = build_normal_network()
    snapshot(net, "2a. Normal, N9 tertinggal", "T2a")
    say("\n  >> N9 online kembali dan melakukan sinkronisasi")
    net.nodes["N9"].online = True
    assert net.sync("N9", say=say)
    say(f"  Saldo setelah replay (N0): {replay(net.nodes['N0'].chain)[0]}")
    assert len({n.head["hash"] for n in net.nodes.values()}) == 1
    snapshot(net, "2b. Normal, tersinkron", "T2b")
    before_chain = copy.deepcopy(net.nodes["N4"].chain)

    title("TAHAP 3: SERANGAN - nilai hash blok #2 pada N4 diubah diam-diam")
    msg_before = net.messages
    old = net.nodes["N4"].chain[2]["hash"]
    attack_hash(net.nodes["N4"], 2)
    tampered_chain = copy.deepcopy(net.nodes["N4"].chain)
    say(f"  hash lama : {old}")
    say(f"  hash baru : {net.nodes['N4'].chain[2]['hash']}")
    say(f"  Pesan jaringan akibat serangan: {net.messages - msg_before}")
    say(f"  Node lain yang mencurigai N4  : {sum('N4' in n.distrusted for n in net.nodes.values())}")
    same_head = net.nodes["N4"].head["hash"] == net.nodes["N0"].head["hash"]
    say(f"  Head N4 == head N0 ?          : {same_head} -> membandingkan head saja TIDAK cukup")
    assert same_head
    snapshot(net, "3. Serangan, belum diketahui", "T3")

    say("\n  Sebelum ada audit, jaringan tetap membuat blok baru:")
    b4 = net.propose_block([make_tx("Citra", "Andi", 25, 2)], say=say)
    assert b4 and "N4" in b4["votes"]
    say("  N4 masih ikut vote karena validasi blok baru hanya memeriksa sambungan ke head lokal.")
    snapshot(net, "3b. Blok #4 terbentuk, masih tak terdeteksi", "T3b")

    title("TAHAP 4: DETEKSI MANIPULASI")
    say("  4a. Self-audit N4 (verifikasi penuh dari genesis):")
    for e in verify_chain(net.nodes["N4"].chain):
        say(f"      blok #{e[0]} [{e[1]}] {e[2]}")
    say("\n  4b. Audit oleh peer (permintaan salinan rantai N4, diverifikasi mandiri):")
    reports = net.audit("N4", say=say)
    assert sum(r["invalid"] for r in reports.values()) == 9
    snapshot(net, "4. Terdeteksi lewat audit", "T4")

    title("TAHAP 5: MEKANISME KONSENSUS")
    canonical, tally = net.canonical()
    n_bad = sum(r["invalid"] for r in reports.values())
    say(f"  Laporan audit: {n_bad}/9 peer menyatakan salinan N4 tidak valid")
    say(f"  Kandidat rantai N4      : lolos verifikasi? {not verify_chain(net.nodes['N4'].chain)}")
    say(f"  Kandidat rantai mayoritas: lolos verifikasi? {not verify_chain(net.nodes['N0'].chain)}")
    say("  QC tiap blok pada rantai kanonik:")
    for b in canonical[1:]:
        say(f"      blok #{b['index']} hash={b['hash'][:12]} tanda tangan sah={count_valid_votes(b)}/{N}")
    say("  KEPUTUSAN: rantai kanonik = rantai lolos verifikasi penuh dengan finalitas tertinggi")
    say("\n  Blok baru diusulkan setelah karantina:")
    b5 = net.propose_block([make_tx("Dewi", "Budi", 10, 2)], say=say)
    assert b5 and "N4" not in b5["votes"] and len(b5["votes"]) == 9
    snapshot(net, "5. Konsensus berjalan tanpa suara N4", "T5")

    title("TAHAP 6: PENOLAKAN DAN PEMULIHAN")
    say("  6a. N4 menawarkan rantainya yang rusak kepada N0:")
    errs = verify_chain(net.nodes["N4"].chain)
    say(f"      N0 menolak: {len(errs)} pelanggaran, pertama = blok #{errs[0][0]} [{errs[0][1]}]")
    say("  6b. Penyimpanan N4 diasumsikan sudah diamankan operator; N4 sinkron ulang.")
    say("      (respons peer pertama sengaja dirusak saat transit untuk menguji validasi)")
    assert net.sync("N4", say=say, tamper_first_response=True)
    say("  6c. Peer mengaudit ulang sebelum mencabut karantina:")
    reports2 = net.audit("N4", say=say)
    for nid, r in reports2.items():
        if not r["invalid"]:
            net.nodes[nid].distrusted.discard("N4")
    snapshot(net, "6. N4 pulih", "T6")
    say("\n  6d. Blok baru setelah pemulihan:")
    b6 = net.propose_block([make_tx("Budi", "Citra", 12, 2)], say=say)
    assert b6 and len(b6["votes"]) == 10
    snapshot(net, "7. Normal kembali (10/10)", "T7")

    title("TAHAP 7: EVALUASI")
    say("  Perbandingan N4 pada blok #2:")
    for label, ch in [("sebelum serangan", before_chain), ("saat diserang", tampered_chain),
                      ("sesudah pulih", net.nodes["N4"].chain)]:
        say(f"    {label:<17} simpan={ch[2]['hash'][:16]} hitung={header_hash(ch[2])[:16]} "
            f"prev(#3)={ch[3]['prev_hash'][:16]} valid={not verify_chain(ch)}")
    say("\n  Ringkasan per tahap:")
    say("  tahap  node_valid  online  tinggi_maks  N4_valid  peer_curiga_N4")
    for s in SNAPSHOTS:
        r = s["rows"]
        say(f"  {s['short']:<6} {sum(x['verifikasi']=='VALID' for x in r):^10} "
            f"{sum(x['online'] for x in r):^6}  {max(x['tinggi'] for x in r):^11}  "
            f"{r[4]['verifikasi']=='VALID'!s:<8}  {r[4]['dicurigai_oleh']:^6}")
    say(f"  Total pesan simulasi: {net.messages}")
    assert all(not verify_chain(n.chain) for n in net.nodes.values())
    assert len({n.head["hash"] for n in net.nodes.values()}) == 1

    title("EKSPERIMEN TAMBAHAN (tiap eksperimen memakai jaringan baru)")
    variants = []
    for name, fn in [("A. Ubah hash saja", attack_hash), ("B. Ubah data saja", attack_data),
                     ("C. Ubah data + hitung ulang seluruh hash", attack_rechain)]:
        x = build_normal_network(quiet)
        x.nodes["N9"].online = True
        x.sync("N9", say=quiet)
        fn(x.nodes["N4"], 2)
        without = verify_chain(x.nodes["N4"].chain, check_qc=False)
        full = verify_chain(x.nodes["N4"].chain)
        head_same = x.nodes["N4"].head["hash"] == x.nodes["N0"].head["hash"]
        row = {"skenario": name,
               "tanpa_QC": sorted({e[1] for e in without}) or "LOLOS",
               "dengan_QC": sorted({e[1] for e in full}) or "LOLOS",
               "head_sama": head_same}
        variants.append(row)
        say(f"\n  {name}\n    cek tanpa QC : {row['tanpa_QC']}\n    cek penuh    : {row['dengan_QC']}"
            f"\n    head sama dengan N0: {head_same}")
        if fn is attack_rechain:
            rechained = copy.deepcopy(x.nodes["N4"].chain)
            say(f"    blok #2 palsu memiliki {count_valid_votes(rechained[2])} tanda tangan sah")
            say("    N4 (giliran proposer) mengusulkan blok di atas rantai palsu:")
            x.round = 4
            r = x.propose_block([make_tx("Citra", "Andi", 1, 2)], say=say)
            assert r is None

    say("\n  D. Node menyembunyikan manipulasi (menyajikan salinan bersih saat diaudit)")
    x = build_normal_network(quiet)
    x.nodes["N9"].online = True
    x.sync("N9", say=quiet)
    x.nodes["N4"].decoy = copy.deepcopy(x.nodes["N4"].chain)
    attack_data(x.nodes["N4"], 2)
    rep = x.audit("N4", say=quiet)
    hidden = sum(r["invalid"] for r in rep.values())
    say(f"    peer yang mendeteksi: {hidden}/9 ; data tersimpan N4 valid? "
        f"{not verify_chain(x.nodes['N4'].chain)}")
    assert hidden == 0

    say("\n  E. Penyerang memegang k kunci validator dan menulis ulang sejarah")
    say("     (uji: apakah node BARU, yang belum punya sejarah, menerima rantai palsu?)")
    base = build_normal_network(quiet).nodes["N0"].chain
    sweep = []
    for k in range(1, N + 1):
        fake_node = Node("N4")
        fake_node.chain = copy.deepcopy(base)
        attack_rechain(fake_node, 2)
        for b in fake_node.chain[2:]:
            b["votes"] = {nid: sign_vote(nid, b["index"], b["hash"]) for nid in NODE_IDS[:k]}
        new_ok = Node("baru").accepts_chain(fake_node.chain) is None
        old_node = Node("lama")
        old_node.chain = copy.deepcopy(base)
        old_ok = old_node.accepts_chain(fake_node.chain) is None
        assert not old_ok
        live = (N - k) >= QUORUM
        sweep.append({"k": k, "node_baru_menerima": new_ok, "node_lama_menerima": old_ok,
                      "jujur_cukup_untuk_kuorum": live})
        say(f"     k={k:<2} node baru menerima={str(new_ok):<5} node lama menerima={old_ok} "
            f"| {N-k} node jujur bisa mencapai kuorum sendiri={live}")
    assert [s["node_baru_menerima"] for s in sweep] == [k >= QUORUM for k in range(1, N + 1)]

    say("\n  F. Liveness: 3 vs 4 node offline")
    for off in (3, 4):
        x = build_normal_network(quiet)
        for n in x.nodes.values():
            n.online = True
        x.sync("N9", say=quiet)
        for nid in NODE_IDS[-off:]:
            x.nodes[nid].online = False
        say(f"   {off} node offline:")
        r = x.propose_block([make_tx("Citra", "Andi", 1, 2)], verbose=False, say=say)
        assert (r is not None) == (off <= F)

    plot_network(net)
    plot_chains([("N4 sebelum serangan", before_chain),
                 ("N4 saat diserang (hash blok #2 diubah)", tampered_chain),
                 ("C: penyerang menghitung ulang semua hash (hanya QC yang gagal)", rechained),
                 ("N4 sesudah pemulihan", net.nodes["N4"].chain)])
    all_rows = [r for s in SNAPSHOTS for r in s["rows"]]
    with open(OUT / "status_node.csv", "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=all_rows[0].keys())
        w.writeheader()
        w.writerows(all_rows)
    (OUT / "eksperimen.json").write_text(json.dumps({"variasi": variants, "kolusi": sweep}, indent=2))
    say("\nSemua assert lulus. Keluaran tersimpan di folder output/")
    (OUT / "simulation_output.txt").write_text("\n".join(LOG), encoding="utf-8")


if __name__ == "__main__":
    main()
