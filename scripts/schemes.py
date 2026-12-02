# Measured densities of published sampling schemes on a random DNA sequence, re-implemented from the
# published descriptions (NOT the authors' code):
#   random minimizer; miniception (Zheng et al. 2020) with s = max(4, k-w);
#   open-closed minimizer (Groot Koerkamp, Liu, Pibiri 2025) with s = 4;
#   mod-minimizer (Groot Koerkamp, Pibiri 2024) with r = 4, t = r + ((k-r) mod w).
# Usage: schemes.py N OUTDIR w1 w2 ...      (k = 1..40)
import sys, os, time
import numpy as np
from numpy.lib.stride_tricks import sliding_window_view as swv
M64 = np.uint64(0xFFFFFFFFFFFFFFFF)
def mix(h):
    h = h.copy()
    h ^= h >> np.uint64(30); h *= np.uint64(0xBF58476D1CE4E5B9)
    h ^= h >> np.uint64(27); h *= np.uint64(0x94D049BB133111EB)
    h ^= h >> np.uint64(31); return h
def mer_hash(seq, t, salt):
    n = len(seq) - t + 1; h = np.zeros(n, dtype=np.uint64); B = np.uint64(1000003)
    with np.errstate(over='ignore'):
        for j in range(t): h = h * B + seq[j:j+n].astype(np.uint64) + np.uint64(1)
        return mix(h ^ np.uint64(salt))
def wargmin(x, w, chunk=1 << 21):
    # position of the leftmost minimum in every length-w window of x, computed in chunks to bound memory
    v = swv(x, w); a = np.empty(len(v), dtype=np.int64)
    for i in range(0, len(v), chunk): a[i:i+chunk] = v[i:i+chunk].argmin(axis=1)
    return a
def density(pos, nk):
    return (1 + int(np.count_nonzero(pos[1:] != pos[:-1]))) / nk
def random_min(seq, w, k):
    h = mer_hash(seq, k, 11); a = wargmin(h, w)
    return density(np.arange(len(a)) + a, len(h))
def syncmer_class(seq, k, s, mode):
    hs = mer_hash(seq, s, 23); off = wargmin(hs, k - s + 1)      # offset of smallest s-mer in each k-mer
    cls = np.full(len(off), 2, dtype=np.uint64)
    closed = (off == 0) | (off == k - s)
    if 'C' in mode: cls[closed] = 1
    if 'O' in mode: cls[off == (k - s)//2] = 0
    return cls
def syncmer_min(seq, w, k, s, mode):
    if k <= s: return random_min(seq, w, k)
    h = mer_hash(seq, k, 11); cls = syncmer_class(seq, k, s, mode)
    key = (cls << np.uint64(62)) | (h >> np.uint64(2)); a = wargmin(key, w)
    return density(np.arange(len(a)) + a, len(h))
def mod_min(seq, w, k, r=4):
    if k <= r: return random_min(seq, w, k)
    t = r + ((k - r) % w); h = mer_hash(seq, t, 37)
    x = wargmin(h, w + k - t); a = x % w
    return density(np.arange(len(a)) + a, len(seq) - k + 1)
if __name__ == "__main__":
    N = int(sys.argv[1]); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
    rng = np.random.default_rng(2026); seq = rng.integers(0, 4, size=N, dtype=np.uint8)
    for w in map(int, sys.argv[3:]):
        with open(os.path.join(out, f'schemes_s4_w{w}.dat'), 'w') as fh:
            fh.write('k random miniception oc modmin\n')
            for k in range(1, 41):
                t0 = time.time()
                r = random_min(seq, w, k); mc = syncmer_min(seq, w, k, max(4, k - w), 'C')
                oc = syncmer_min(seq, w, k, 4, 'OC'); mm = mod_min(seq, w, k)
                fh.write(f"{k} {r:.6f} {mc:.6f} {oc:.6f} {mm:.6f}\n"); fh.flush()
                print(w, k, f"{r:.4f} {mc:.4f} {oc:.4f} {mm:.4f} [{time.time()-t0:.1f}s]", flush=True)
