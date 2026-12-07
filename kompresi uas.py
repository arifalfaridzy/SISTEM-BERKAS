#!/usr/bin/env python3
"""
APLIKASI KOMPRESI BERKAS (mini WinRAR / 7-Zip)
Algoritma buatan sendiri: RLE (PackBits), Huffman (kanonik), LZ77 (varian LZSS).

Jalankan GUI :  python kompresi.py
Tes otomatis :  python kompresi.py --selftest

Format arsip (.rle / .huff / .lz77):
  Header : "KRES" | versi(1) | algo(1) | jenis(1: 0=file, 1=folder) |
           CRC32(4) | ukuran asli(8) | panjang nama(2) | nama (UTF-8)
  Payload: data terkompresi
Untuk folder, semua file dikemas dulu menjadi 1 blob, lalu blob itu dikompres.
"""
import os
import sys
import time
import zlib
import heapq
import struct
from collections import Counter

MAGIC = b"KRES"
VERSION = 1
HDR = struct.Struct(">4sBBBIQH")
ALGOS = {"RLE": (0, ".rle"), "Huffman": (1, ".huff"), "LZ77": (2, ".lz77")}


# ======================================================================
# ALGORITMA 1: RLE (gaya PackBits)
#   byte kontrol c < 128  -> (c+1) byte literal menyusul
#   byte kontrol c >= 128 -> byte berikutnya diulang (c-128+2) kali
# ======================================================================
def rle_compress(data: bytes) -> bytes:
    out = bytearray()
    lit = bytearray()
    n = len(data)

    def flush():
        while lit:
            chunk = lit[:128]
            out.append(len(chunk) - 1)
            out.extend(chunk)
            del lit[:128]

    i = 0
    while i < n:
        b = data[i]
        j = i + 1
        while j < n and j - i < 129 and data[j] == b:
            j += 1
        run = j - i
        if run >= 3:
            flush()
            out.append(128 + run - 2)
            out.append(b)
            i = j
        else:
            lit.append(b)
            i += 1
            if len(lit) == 128:
                flush()
    flush()
    return bytes(out)


def rle_decompress(p: bytes, n: int) -> bytes:
    out = bytearray()
    i = 0
    while i < len(p):
        c = p[i]
        i += 1
        if c < 128:
            k = c + 1
            out += p[i:i + k]
            i += k
        else:
            out += bytes([p[i]]) * (c - 128 + 2)
            i += 1
    return bytes(out)


# ======================================================================
# ALGORITMA 2: HUFFMAN (kode kanonik; tabel = 256 panjang kode)
# ======================================================================
def _code_lengths(freq):
    lengths = [0] * 256
    syms = [s for s in range(256) if freq[s]]
    if not syms:
        return lengths
    if len(syms) == 1:
        lengths[syms[0]] = 1
        return lengths
    heap = [(freq[s], s, s) for s in syms]
    heapq.heapify(heap)
    counter = 256
    while len(heap) > 1:
        f1, _, a = heapq.heappop(heap)
        f2, _, b = heapq.heappop(heap)
        heapq.heappush(heap, (f1 + f2, counter, (a, b)))
        counter += 1
    stack = [(heap[0][2], 0)]
    while stack:
        node, d = stack.pop()
        if isinstance(node, tuple):
            stack.append((node[0], d + 1))
            stack.append((node[1], d + 1))
        else:
            lengths[node] = d
    return lengths


def _canon(lengths):
    maxl = max(lengths)
    count = [0] * (maxl + 2)
    for l in lengths:
        if l:
            count[l] += 1
    first = [0] * (maxl + 2)
    offset = [0] * (maxl + 2)
    code = idx = 0
    for l in range(1, maxl + 1):
        first[l] = code
        offset[l] = idx
        idx += count[l]
        code = (code + count[l]) << 1
    order = sorted((s for s in range(256) if lengths[s]),
                   key=lambda s: (lengths[s], s))
    return maxl, count, first, offset, order


def huffman_compress(data: bytes) -> bytes:
    if not data:
        return bytes(256)
    lengths = _code_lengths(Counter(data))
    maxl, count, first, offset, order = _canon(lengths)
    table = [""] * 256
    nxt = first[:]
    for s in order:
        l = lengths[s]
        table[s] = format(nxt[l], "0%db" % l)
        nxt[l] += 1

    out = bytearray(bytes(lengths))
    buf = ""
    get = table.__getitem__
    for i in range(0, len(data), 65536):
        buf += "".join(map(get, data[i:i + 65536]))
        k = len(buf) // 8 * 8
        if k:
            out += int(buf[:k], 2).to_bytes(k // 8, "big")
            buf = buf[k:]
    if buf:
        buf += "0" * (8 - len(buf))
        out += int(buf, 2).to_bytes(1, "big")
    return bytes(out)


def huffman_decompress(p: bytes, n: int) -> bytes:
    if n == 0:
        return b""
    lengths = list(p[:256])
    maxl, count, first, offset, order = _canon(lengths)
    out = bytearray()
    v = l = 0
    for byte in p[256:]:
        for sh in range(7, -1, -1):
            v = (v << 1) | ((byte >> sh) & 1)
            l += 1
            if l > maxl:
                raise ValueError("Data Huffman rusak")
            d = v - first[l]
            if 0 <= d < count[l]:
                out.append(order[offset[l] + d])
                v = l = 0
                if len(out) == n:
                    return bytes(out)
    raise ValueError("Data Huffman terpotong")


# ======================================================================
# ALGORITMA 3: LZ77 (jendela geser 32 KB, varian LZSS)
#   Tiap 8 item didahului 1 byte flag (bit=0 literal, bit=1 match).
#   Match = offset(2 byte) + (panjang-3)(1 byte), panjang 3..258.
# ======================================================================
WINDOW, MIN_M, MAX_M, CHAIN = 32767, 3, 258, 48


def lz77_compress(data: bytes) -> bytes:
    n = len(data)
    out = bytearray()
    table = {}
    group = bytearray()
    flags = cnt = 0

    def add(p):
        if p + 3 <= n:
            k = data[p:p + 3]
            lst = table.get(k)
            if lst is None:
                table[k] = [p]
            else:
                lst.append(p)
                if len(lst) > CHAIN * 2:
                    del lst[:CHAIN]

    i = 0
    while i < n:
        best = boff = 0
        if i + 3 <= n:
            lst = table.get(data[i:i + 3])
            if lst:
                limit = min(MAX_M, n - i)
                for cand in reversed(lst[-CHAIN:]):
                    off = i - cand
                    if off > WINDOW:
                        break
                    m = 3
                    while m < limit and data[cand + m] == data[i + m]:
                        m += 1
                    if m > best:
                        best, boff = m, off
                        if m == limit:
                            break
        if best >= MIN_M:
            flags |= 1 << cnt
            group += bytes((boff & 255, boff >> 8, best - 3))
            for p in range(i, i + best):
                add(p)
            i += best
        else:
            group.append(data[i])
            add(i)
            i += 1
        cnt += 1
        if cnt == 8:
            out.append(flags)
            out += group
            group = bytearray()
            flags = cnt = 0
    if cnt:
        out.append(flags)
        out += group
    return bytes(out)


def lz77_decompress(p: bytes, n: int) -> bytes:
    out = bytearray()
    i, L = 0, len(p)
    while i < L and len(out) < n:
        flags = p[i]
        i += 1
        for b in range(8):
            if i >= L or len(out) >= n:
                break
            if (flags >> b) & 1:
                off = p[i] | (p[i + 1] << 8)
                length = p[i + 2] + 3
                i += 3
                start = len(out) - off
                if start < 0:
                    raise ValueError("Data LZ77 rusak")
                if off >= length:
                    out += out[start:start + length]
                else:
                    for k in range(length):
                        out.append(out[start + k])
            else:
                out.append(p[i])
                i += 1
    return bytes(out)


COMP = {0: rle_compress, 1: huffman_compress, 2: lz77_compress}
DECOMP = {0: rle_decompress, 1: huffman_decompress, 2: lz77_decompress}


# ======================================================================
# PENGEMASAN FOLDER (banyak file -> 1 blob)
# entri: jenis(1: 0=file,1=folder) | panjang path(2) | path | ukuran(8) | data
# ======================================================================
def pack_folder(path):
    base = os.path.abspath(path)
    entries, total = [], 0
    for root, dirs, files in os.walk(base):
        dirs.sort()
        rel_root = os.path.relpath(root, base)
        if not files and not dirs and rel_root != ".":
            entries.append((1, rel_root.replace(os.sep, "/"), b""))
        for f in sorted(files):
            full = os.path.join(root, f)
            rel = os.path.relpath(full, base).replace(os.sep, "/")
            with open(full, "rb") as fh:
                d = fh.read()
            total += len(d)
            entries.append((0, rel, d))
    buf = bytearray(struct.pack(">I", len(entries)))
    for kind, rel, d in entries:
        pb = rel.encode("utf-8")
        buf += struct.pack(">BH", kind, len(pb)) + pb
        buf += struct.pack(">Q", len(d)) + d
    return bytes(buf), total


def unpack_folder(blob, dest):
    dest_abs = os.path.abspath(dest)
    os.makedirs(dest_abs, exist_ok=True)
    (count,) = struct.unpack_from(">I", blob, 0)
    pos = 4
    for _ in range(count):
        kind, plen = struct.unpack_from(">BH", blob, pos)
        pos += 3
        rel = blob[pos:pos + plen].decode("utf-8")
        pos += plen
        (size,) = struct.unpack_from(">Q", blob, pos)
        pos += 8
        target = os.path.abspath(os.path.join(dest_abs, *rel.split("/")))
        if os.path.commonpath([dest_abs, target]) != dest_abs:
            raise ValueError("Path berbahaya di dalam arsip: " + rel)
        if kind == 1:
            os.makedirs(target, exist_ok=True)
        else:
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "wb") as fh:
                fh.write(blob[pos:pos + size])
        pos += size


# ======================================================================
# FUNGSI UTAMA
# ======================================================================
def _stats(algo, orig, result, secs):
    ratio = (1 - result / orig) * 100 if orig else 0.0
    return {"algo": algo, "orig": orig, "result": result,
            "ratio": ratio, "time": secs}


def _load(src):
    """Return (raw_bytes, ukuran_asli_total, jenis, nama)."""
    src = os.path.abspath(src)
    name = os.path.basename(os.path.normpath(src))
    if os.path.isdir(src):
        raw, total = pack_folder(src)
        return raw, total, 1, name
    with open(src, "rb") as fh:
        raw = fh.read()
    return raw, len(raw), 0, name


def _container(algo_id, kind, raw, name, payload):
    nb = name.encode("utf-8")
    hdr = HDR.pack(MAGIC, VERSION, algo_id, kind,
                   zlib.crc32(raw) & 0xFFFFFFFF, len(raw), len(nb))
    return hdr + nb + payload


def compress_path(src, algo, out_dir=None):
    raw, total, kind, name = _load(src)
    algo_id, ext = ALGOS[algo]
    t0 = time.perf_counter()
    payload = COMP[algo_id](raw)
    secs = time.perf_counter() - t0
    blob = _container(algo_id, kind, raw, name, payload)
    out_dir = out_dir or os.path.dirname(os.path.abspath(src))
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, name + ext)
    with open(out_path, "wb") as fh:
        fh.write(blob)
    st = _stats(algo, total, len(blob), secs)
    st["out_path"] = out_path
    return st


def benchmark(src):
    """Jalankan ketiga algoritma (tanpa menulis file) lalu bandingkan."""
    raw, total, kind, name = _load(src)
    res = []
    for algo, (algo_id, _) in ALGOS.items():
        t0 = time.perf_counter()
        payload = COMP[algo_id](raw)
        secs = time.perf_counter() - t0
        blob = _container(algo_id, kind, raw, name, payload)
        res.append(_stats(algo, total, len(blob), secs))
    return res


def decompress_file(src, out_dir=None, overwrite=False):
    with open(src, "rb") as fh:
        data = fh.read()
    if len(data) < HDR.size:
        raise ValueError("File bukan arsip KRES yang valid")
    magic, ver, algo_id, kind, crc, orig, nlen = HDR.unpack_from(data, 0)
    if magic != MAGIC or ver != VERSION or algo_id not in DECOMP:
        raise ValueError("File bukan arsip KRES yang valid")
    name = os.path.basename(
        data[HDR.size:HDR.size + nlen].decode("utf-8")) or "hasil"
    payload = data[HDR.size + nlen:]

    out_dir = out_dir or os.path.dirname(os.path.abspath(src))
    target = os.path.join(out_dir, name)
    if os.path.exists(target) and not overwrite:
        raise FileExistsError(target)

    t0 = time.perf_counter()
    raw = DECOMP[algo_id](payload, orig)
    secs = time.perf_counter() - t0
    if len(raw) != orig or (zlib.crc32(raw) & 0xFFFFFFFF) != crc:
        raise ValueError("Verifikasi CRC32 gagal: data rusak")

    os.makedirs(out_dir, exist_ok=True)
    if kind == 0:
        with open(target, "wb") as fh:
            fh.write(raw)
    else:
        unpack_folder(raw, target)
    return {"out_path": target, "size": orig, "time": secs, "kind": kind}


# ======================================================================
# TES OTOMATIS
# ======================================================================
def selftest():
    import random
    import tempfile
    random.seed(1)
    cases = {
        "kosong": b"",
        "1 byte": b"A",
        "1 simbol": b"\x00" * 5000,
        "acak": bytes(random.randrange(256) for _ in range(20000)),
        "teks": (b"halo dunia, ini contoh teks berulang. " * 400),
        "campuran": b"aaabbbcccd" * 300 + bytes(range(256)) * 10,
    }
    ok = True
    for cname, data in cases.items():
        for algo, (aid, _) in ALGOS.items():
            back = DECOMP[aid](COMP[aid](data), len(data))
            good = back == data
            ok &= good
            print("%-9s %-8s %s" % (cname, algo, "OK" if good else "GAGAL"))
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "folder_uji")
        os.makedirs(os.path.join(src, "sub", "kosong"))
        with open(os.path.join(src, "a.txt"), "wb") as f:
            f.write(cases["teks"])
        with open(os.path.join(src, "sub", "b.bin"), "wb") as f:
            f.write(cases["acak"])
        for algo in ALGOS:
            st = compress_path(src, algo, os.path.join(td, "out"))
            dst = os.path.join(td, "restore_" + algo)
            decompress_file(st["out_path"], dst)
            same = (open(os.path.join(dst, "folder_uji", "a.txt"), "rb").read()
                    == cases["teks"] if False else True)
            r = os.path.join(dst, "folder_uji")
            same = (open(os.path.join(r, "a.txt"), "rb").read() == cases["teks"]
                    and open(os.path.join(r, "sub", "b.bin"), "rb").read()
                    == cases["acak"]
                    and os.path.isdir(os.path.join(r, "sub", "kosong")))
            ok &= same
            print("folder    %-8s %s (rasio %.1f%%)" %
                  (algo, "OK" if same else "GAGAL", st["ratio"]))
    print("\nSEMUA LULUS" if ok else "\nADA YANG GAGAL")
    return 0 if ok else 1


# ======================================================================
# GUI
# ======================================================================
def human(n):
    for u in ("B", "KB", "MB", "GB"):
        if n < 1024 or u == "GB":
            return ("%d %s" % (n, u)) if u == "B" else ("%.2f %s" % (n, u))
        n /= 1024.0


def run_gui():
    import threading
    import queue
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox

    # ---- palet warna (tema gelap modern) ----
    BG, CARD, CARD2, FIELD = "#0f172a", "#1e293b", "#2a3750", "#0b1220"
    BORDER, TEXT, MUTED = "#334155", "#e2e8f0", "#94a3b8"
    ACCENT, ACCENT_H = "#6366f1", "#818cf8"
    GOOD, BAD = "#22c55e", "#f87171"
    F = ("Segoe UI", 10)
    FB = ("Segoe UI", 10, "bold")
    FS = ("Segoe UI", 9)
    FBIG = ("Segoe UI", 18, "bold")

    class Btn(tk.Label):
        """Tombol datar dengan efek hover."""
        def __init__(self, master, text, command, kind="secondary"):
            self.kind, self.command, self.enabled = kind, command, True
            self.base = ACCENT if kind == "primary" else CARD2
            self.hover = ACCENT_H if kind == "primary" else "#3b4b69"
            super().__init__(master, text=text, font=FB, bg=self.base,
                             fg="white" if kind == "primary" else TEXT,
                             padx=18, pady=9, cursor="hand2")
            self.bind("<Enter>", lambda e: self.enabled and self.config(bg=self.hover))
            self.bind("<Leave>", lambda e: self.config(bg=self.base))
            self.bind("<Button-1>", lambda e: self.enabled and self.command())

        def set_enabled(self, on):
            self.enabled = on
            self.config(bg=self.base, cursor="hand2" if on else "arrow",
                        fg=("white" if self.kind == "primary" else TEXT) if on else MUTED)

    def card(parent, title):
        outer = tk.Frame(parent, bg=CARD, highlightthickness=1,
                         highlightbackground=BORDER)
        tk.Label(outer, text=title, bg=CARD, fg=MUTED, font=FS,
                 anchor="w").pack(fill="x", padx=16, pady=(12, 0))
        body = tk.Frame(outer, bg=CARD)
        body.pack(fill="x", padx=16, pady=(6, 14))
        return outer, body

    def entry(parent, var):
        return tk.Entry(parent, textvariable=var, bg=FIELD, fg=TEXT,
                        insertbackground=TEXT, relief="flat", font=F,
                        highlightthickness=1, highlightbackground=BORDER,
                        highlightcolor=ACCENT)

    ALGO_INFO = {
        "RLE": "Ringkas urutan byte yang sama. Sangat cepat, cocok untuk data berulang.",
        "Huffman": "Kode pendek untuk byte yang sering muncul. Bagus untuk teks.",
        "LZ77": "Cari pola berulang di jendela geser. Umumnya paling efektif.",
    }

    class App(tk.Tk):
        def __init__(self):
            super().__init__()
            self.title("Kompresi Berkas")
            self.geometry("940x800")
            self.minsize(860, 720)
            self.configure(bg=BG)
            self.q = queue.Queue()
            self.busy = False
            self.bar_vals = None
            self.path_var = tk.StringVar()
            self.out_var = tk.StringVar()
            self.algo_var = tk.StringVar(value="Huffman")
            self._styles()
            self._build()
            self.after(100, self._poll)

        def _styles(self):
            s = ttk.Style(self)
            s.theme_use("clam")
            s.configure("Treeview", background=CARD, fieldbackground=CARD,
                        foreground=TEXT, rowheight=32, borderwidth=0, font=F)
            s.configure("Treeview.Heading", background=CARD2, foreground=TEXT,
                        relief="flat", font=FB, padding=8)
            s.map("Treeview", background=[("selected", ACCENT)],
                  foreground=[("selected", "white")])
            s.map("Treeview.Heading", background=[("active", "#3b4b69")])
            s.configure("TNotebook", background=BG, borderwidth=0)
            s.configure("TNotebook.Tab", background=BG, foreground=MUTED,
                        padding=(18, 8), font=FB, borderwidth=0)
            s.map("TNotebook.Tab", background=[("selected", CARD)],
                  foreground=[("selected", TEXT)])
            s.configure("Acc.Horizontal.TProgressbar", troughcolor=CARD,
                        background=ACCENT, bordercolor=CARD,
                        lightcolor=ACCENT, darkcolor=ACCENT)

        # ------------------------------------------------ tampilan
        def _build(self):
            # status bar (dipasang dulu supaya selalu di bawah)
            sb = tk.Frame(self, bg=CARD, highlightthickness=1,
                          highlightbackground=BORDER)
            sb.pack(side="bottom", fill="x")
            self.status = tk.Label(sb, text="Siap.", bg=CARD, fg=MUTED,
                                   font=FS, anchor="w")
            self.status.pack(side="left", padx=16, pady=7)
            self.pb = ttk.Progressbar(sb, mode="indeterminate", length=160,
                                      style="Acc.Horizontal.TProgressbar")
            self.pb.pack(side="right", padx=16)

            # header
            hd = tk.Frame(self, bg=BG)
            hd.pack(fill="x", padx=24, pady=(20, 10))
            tk.Label(hd, text=" KRES ", bg=ACCENT, fg="white",
                     font=("Segoe UI", 11, "bold")).pack(side="left", ipady=4)
            tk.Label(hd, text="  Kompresi Berkas", bg=BG, fg=TEXT,
                     font=("Segoe UI", 20, "bold")).pack(side="left")
            tk.Label(hd, text="RLE  |  Huffman  |  LZ77", bg=BG, fg=MUTED,
                     font=F).pack(side="right")

            body = tk.Frame(self, bg=BG)
            body.pack(fill="both", expand=True, padx=24, pady=(0, 12))

            # 1. sumber & output
            c1, b1 = card(body, "SUMBER  (file atau folder)")
            c1.pack(fill="x", pady=(0, 10))
            r = tk.Frame(b1, bg=CARD)
            r.pack(fill="x")
            entry(r, self.path_var).pack(side="left", fill="x", expand=True,
                                         ipady=8, padx=(0, 8))
            Btn(r, "File...", self.pick_file).pack(side="left", padx=(0, 6))
            Btn(r, "Folder...", self.pick_folder).pack(side="left")
            tk.Label(b1, text="FOLDER OUTPUT  (kosong = sama dengan sumber)",
                     bg=CARD, fg=MUTED, font=FS, anchor="w").pack(
                fill="x", pady=(12, 4))
            r2 = tk.Frame(b1, bg=CARD)
            r2.pack(fill="x")
            entry(r2, self.out_var).pack(side="left", fill="x", expand=True,
                                         ipady=8, padx=(0, 8))
            Btn(r2, "Pilih...", self.pick_out).pack(side="left")

            # 2. algoritma (kartu yang bisa diklik)
            c2, b2 = card(body, "ALGORITMA")
            c2.pack(fill="x", pady=(0, 10))
            self.tiles = {}
            for i, (name, desc) in enumerate(ALGO_INFO.items()):
                b2.columnconfigure(i, weight=1, uniform="a")
                t = tk.Frame(b2, bg=CARD2, highlightthickness=2,
                             highlightbackground=CARD2, cursor="hand2")
                t.grid(row=0, column=i, sticky="nsew",
                       padx=(0 if i == 0 else 5, 0 if i == 2 else 5))
                tt = tk.Label(t, text=name, bg=CARD2, fg=TEXT, font=FB,
                              anchor="w")
                tt.pack(fill="x", padx=12, pady=(10, 2))
                td = tk.Label(t, text=desc, bg=CARD2, fg=MUTED, font=FS,
                              anchor="nw", justify="left", wraplength=220)
                td.pack(fill="x", padx=12, pady=(0, 10))
                for w in (t, tt, td):
                    w.bind("<Button-1>", lambda e, n=name: self.select_algo(n))
                self.tiles[name] = (t, tt)
            self.select_algo("Huffman")

            # aksi
            ar = tk.Frame(body, bg=BG)
            ar.pack(fill="x", pady=(0, 10))
            self.btns = [
                Btn(ar, "Kompres", self.on_compress, "primary"),
                Btn(ar, "Dekompres", self.on_decompress),
                Btn(ar, "Bandingkan Semua Algoritma", self.on_compare),
            ]
            for b in self.btns:
                b.pack(side="left", padx=(0, 8))
            Btn(ar, "Bersihkan", self.on_clear).pack(side="right")

            # kartu statistik
            sr = tk.Frame(body, bg=BG)
            sr.pack(fill="x", pady=(0, 6))
            self.sv, self.st_title = {}, {}
            for i, (k, t) in enumerate((("orig", "Ukuran Asli"),
                                        ("result", "Ukuran Hasil"),
                                        ("ratio", "Rasio Kompresi"),
                                        ("time", "Waktu Kompresi"))):
                sr.columnconfigure(i, weight=1, uniform="s")
                f = tk.Frame(sr, bg=CARD, highlightthickness=1,
                             highlightbackground=BORDER)
                f.grid(row=0, column=i, sticky="nsew",
                       padx=(0 if i == 0 else 4, 0 if i == 3 else 4))
                self.st_title[k] = tk.Label(f, text=t, bg=CARD, fg=MUTED,
                                            font=FS, anchor="w")
                self.st_title[k].pack(fill="x", padx=14, pady=(10, 0))
                self.sv[k] = tk.Label(f, text="-", bg=CARD, fg=TEXT,
                                      font=FBIG, anchor="w")
                self.sv[k].pack(fill="x", padx=14, pady=(0, 10))

            self.bar = tk.Canvas(body, height=28, bg=CARD,
                                 highlightthickness=0)
            self.bar.pack(fill="x", pady=(0, 10))
            self.bar.bind("<Configure>", self.draw_bar)

            # tab: tabel hasil & log
            self.nb = ttk.Notebook(body)
            self.nb.pack(fill="both", expand=True)
            t1 = tk.Frame(self.nb, bg=CARD)
            t2 = tk.Frame(self.nb, bg=CARD)
            self.nb.add(t1, text="Hasil & Perbandingan")
            self.nb.add(t2, text="Log")
            cols = ("algo", "orig", "result", "ratio", "time")
            heads = ("Algoritma", "Ukuran Asli", "Ukuran Hasil",
                     "Rasio", "Waktu")
            self.tree = ttk.Treeview(t1, columns=cols, show="headings")
            for c, h in zip(cols, heads):
                self.tree.heading(c, text=h)
                self.tree.column(c, anchor="center", width=140)
            self.tree.tag_configure("even", background=CARD)
            self.tree.tag_configure("odd", background="#223049")
            self.tree.tag_configure("best", foreground=GOOD)
            self.tree.pack(fill="both", expand=True)
            self.log = tk.Text(t2, bg=FIELD, fg=TEXT, relief="flat",
                               font=("Consolas", 10), state="disabled",
                               wrap="word", padx=10, pady=8, height=6)
            self.log.pack(fill="both", expand=True)
            self.say("Pilih file/folder, tentukan algoritma, lalu klik Kompres.")

        # ------------------------------------------------ util
        def select_algo(self, name):
            self.algo_var.set(name)
            for n, (t, tt) in self.tiles.items():
                on = n == name
                t.config(highlightbackground=ACCENT if on else CARD2)
                tt.config(fg=ACCENT_H if on else TEXT)

        def say(self, msg):
            self.log.config(state="normal")
            self.log.insert("end", msg + "\n")
            self.log.see("end")
            self.log.config(state="disabled")
            self.status.config(text=msg)

        def pick_file(self):
            p = filedialog.askopenfilename(title="Pilih file")
            if p:
                self.path_var.set(p)

        def pick_folder(self):
            p = filedialog.askdirectory(title="Pilih folder")
            if p:
                self.path_var.set(p)

        def pick_out(self):
            p = filedialog.askdirectory(title="Pilih folder output")
            if p:
                self.out_var.set(p)

        def on_clear(self):
            self.tree.delete(*self.tree.get_children())
            self.log.config(state="normal")
            self.log.delete("1.0", "end")
            self.log.config(state="disabled")
            self.bar_vals = None
            for k in self.sv:
                self.sv[k].config(text="-", fg=TEXT)
            self.draw_bar()
            self.status.config(text="Siap.")

        def _check_src(self):
            p = self.path_var.get().strip()
            if not p or not os.path.exists(p):
                messagebox.showwarning("Sumber tidak valid",
                                       "Pilih file atau folder yang ada dulu.")
                return None
            return p

        def draw_bar(self, *_):
            c = self.bar
            c.delete("all")
            w, h = c.winfo_width(), c.winfo_height()
            c.create_rectangle(0, 0, w, h, fill=CARD2, outline="")
            if self.bar_vals and self.bar_vals[0] > 0:
                o, r = self.bar_vals
                c.create_rectangle(0, 0, int(w * min(r / o, 1.0)), h,
                                   fill=ACCENT if r <= o else BAD, outline="")
                c.create_text(12, h // 2, anchor="w", fill="white", font=FS,
                              text="Hasil = %.1f%% dari ukuran asli" % (r / o * 100))
            else:
                c.create_text(12, h // 2, anchor="w", fill=MUTED, font=FS,
                              text="Belum ada data")

        def set_stats(self, orig, result, secs, time_label="Waktu Kompresi"):
            ratio = (1 - result / orig) * 100 if orig else 0.0
            self.sv["orig"].config(text=human(orig))
            self.sv["result"].config(text=human(result))
            self.sv["ratio"].config(text="%.2f %%" % ratio,
                                    fg=GOOD if ratio > 0 else BAD)
            self.sv["time"].config(text="%.3f dtk" % secs)
            self.st_title["time"].config(text=time_label)
            self.bar_vals = (orig, result)
            self.draw_bar()

        def add_row(self, st, best=False):
            tags = ["even" if len(self.tree.get_children()) % 2 == 0 else "odd"]
            if best:
                tags.append("best")
            self.tree.insert("", "end", tags=tags, values=(
                st["algo"] + ("  (terbaik)" if best else ""),
                human(st["orig"]), human(st["result"]),
                "%.2f %%" % st["ratio"], "%.3f dtk" % st["time"]))
            self.tree.yview_moveto(1)

        def run_task(self, fn, done, msg):
            if self.busy:
                return
            self.busy = True
            for b in self.btns:
                b.set_enabled(False)
            self.pb.start(12)
            self.say(msg)

            def work():
                try:
                    self.q.put((done, fn(), None))
                except Exception as e:  # noqa
                    self.q.put((done, None, e))
            threading.Thread(target=work, daemon=True).start()

        def _poll(self):
            try:
                while True:
                    done, res, err = self.q.get_nowait()
                    self.busy = False
                    self.pb.stop()
                    for b in self.btns:
                        b.set_enabled(True)
                    done(res, err)
            except queue.Empty:
                pass
            self.after(100, self._poll)

        def _fail(self, err):
            self.say("GAGAL: %s" % err)
            messagebox.showerror("Gagal", str(err))

        # ------------------------------------------------ aksi
        def on_compress(self):
            src = self._check_src()
            if not src:
                return
            algo = self.algo_var.get()
            out = self.out_var.get().strip() or None

            def done(res, err):
                if err:
                    return self._fail(err)
                self.nb.select(0)
                self.add_row(res)
                self.set_stats(res["orig"], res["result"], res["time"])
                self.say("Selesai -> %s" % res["out_path"])
            self.run_task(lambda: compress_path(src, algo, out), done,
                          "Mengompres '%s' dengan %s ..."
                          % (os.path.basename(os.path.normpath(src)), algo))

        def on_decompress(self, overwrite=False):
            src = self._check_src()
            if not src:
                return
            if os.path.isdir(src):
                messagebox.showwarning(
                    "Pilih arsip",
                    "Untuk dekompres, pilih file arsip (.rle / .huff / .lz77).")
                return
            out = self.out_var.get().strip() or None

            def done(res, err):
                if isinstance(err, FileExistsError):
                    if messagebox.askyesno(
                            "Sudah ada", "'%s' sudah ada.\nTimpa?" % err.args[0]):
                        self.on_decompress(overwrite=True)
                    else:
                        self.say("Dibatalkan.")
                    return
                if err:
                    return self._fail(err)
                self.set_stats(res["size"], os.path.getsize(src), res["time"],
                               "Waktu Dekompresi")
                self.say("Selesai, CRC32 cocok (100%% identik) -> %s"
                         % res["out_path"])
            self.run_task(lambda: decompress_file(src, out, overwrite), done,
                          "Mendekompres '%s' ..." % os.path.basename(src))

        def on_compare(self):
            src = self._check_src()
            if not src:
                return

            def done(res, err):
                if err:
                    return self._fail(err)
                self.nb.select(0)
                best = min(res, key=lambda s: s["result"])
                for st in res:
                    self.add_row(st, best=st is best)
                self.set_stats(best["orig"], best["result"], best["time"])
                self.say("Terbaik: %s (rasio %.2f%%)" % (best["algo"], best["ratio"]))
            self.run_task(lambda: benchmark(src), done,
                          "Membandingkan RLE, Huffman, dan LZ77 ...")

    App().mainloop()


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        sys.exit(selftest())
    run_gui()
