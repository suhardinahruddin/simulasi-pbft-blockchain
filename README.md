# Simulasi Jaringan Blockchain 10 Node dengan PBFT

Simulasi Python untuk mempelajari integritas data, deteksi manipulasi hash, node Byzantine, dan konsensus PBFT pada jaringan 10 node.

## Parameter utama
- n = 10 node, f = 3 node Byzantine yang dapat ditoleransi, kuorum 2f+1 = 7
- Fase PBFT: PRE-PREPARE, PREPARE, COMMIT, dilengkapi view change dan state transfer
- Pesan per blok: 180 (9 + 81 + 90), kompleksitas O(n²)
- Kriptografi: hash berantai SHA-256, merkle root, tanda tangan Ed25519, quorum certificate

## Isi repositori
| File | Keterangan |
|---|---|
| `pbft_sim.py` | Simulasi PBFT lengkap, skenario serangan, dan benchmark |
| `blockchain_sim.py` | Versi awal: simulasi 10 node dengan voting kuorum dan visualisasi |
| `simulator_interaktif/index.html` | Simulator interaktif, cukup dibuka di browser |

## Cara menjalankan
Butuh Python 3.10 atau lebih baru.

```bash
pip install -r requirements.txt

# Simulasi PBFT: semua skenario
python pbft_sim.py --all

# Benchmark waktu, memori, dan jumlah pesan
python pbft_sim.py --bench

# Simulasi versi awal (menghasilkan grafik)
python blockchain_sim.py
```

Opsi `--blocks N` pada `pbft_sim.py` mengatur jumlah blok yang diproses.

Untuk simulator interaktif, buka `simulator_interaktif/index.html` dengan browser (klik dua kali, atau Live Server di VS Code).

## Catatan penting
- Model sengaja disederhanakan untuk keperluan belajar, bukan implementasi produksi.
- Jaringan dan waktu disimulasikan (waktu virtual), bukan jaringan nyata.
- Hasil benchmark diukur pada mesin x86_64, bukan Intel Core i3. Angka pada i3 belum diukur.
- Serangan oleh lebih dari f node (misalnya 4 dari 10) memang dapat memecah konsensus; ini bagian dari skenario uji.

## Lisensi
Tambahkan berkas `LICENSE` sesuai pilihan Anda (misalnya MIT).
