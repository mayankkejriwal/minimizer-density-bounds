# Densities of the four re-implemented sampling schemes on real genomic sequences.
# Each FASTA file is read, converted to upper case, and every character other than A, C, G, T is removed
# (the convention of Kille et al. 2024). The remaining sequence is treated as one string.
# Usage: realdata.py OUTFILE FASTA1 FASTA2 ...        [parameters: the (w,k) pairs of Table 2]
#        realdata.py --curves OUTDIR TAG FASTA        [w = 5, 12, 19 and k = 1..40, written to OUTDIR/real_TAG_w<w>.dat]
import sys, time
import numpy as np
import schemes
PARAMS = [(5, 31), (12, 20), (19, 19)]
def load(path):
    raw = open(path, 'rb').read()
    name = raw[1:raw.index(b'\n')].decode()
    body = np.frombuffer(raw, dtype=np.uint8, offset=raw.index(b'\n') + 1)
    lut = np.full(256, 255, dtype=np.uint8)
    for i, c in enumerate(b'ACGT'): lut[c] = i; lut[c + 32] = i
    seq = lut[body]; letters = int(np.count_nonzero((body != 10) & (body != 13)))
    seq = seq[seq != 255]
    return name, np.ascontiguousarray(seq), letters
def run(seq, w, k):
    return {"random": schemes.random_min(seq, w, k), "miniception": schemes.syncmer_min(seq, w, k, max(4, k - w), 'C'),
            "oc": schemes.syncmer_min(seq, w, k, 4, 'OC'), "modmin": schemes.mod_min(seq, w, k)}
if __name__ == "__main__" and sys.argv[1] == "--curves":
    import os
    out, tag = sys.argv[2], sys.argv[3]; name, seq, letters = load(sys.argv[4])
    for w in (5, 12, 19):
        with open(os.path.join(out, f"real_{tag}_w{w}.dat"), 'w') as fh:
            fh.write('k random miniception oc modmin\n')
            for k in range(1, 41):
                d = run(seq, w, k)
                fh.write(f"{k} {d['random']:.6f} {d['miniception']:.6f} {d['oc']:.6f} {d['modmin']:.6f}\n"); fh.flush()
                print(tag, w, k, flush=True)
elif __name__ == "__main__":
    with open(sys.argv[1], 'w') as fh:
        for path in sys.argv[2:]:
            name, seq, letters = load(path)
            comp = np.bincount(seq, minlength=4) / len(seq)
            head = f"# {name}\n# letters {letters}  ACGT {len(seq)}  removed {letters - len(seq)}  GC {comp[1] + comp[2]:.4f}"
            print(head, flush=True); fh.write(head + "\nw k random miniception oc modmin\n")
            for w, k in PARAMS:
                t0 = time.time(); d = run(seq, w, k)
                line = f"{w} {k} {d['random']:.6f} {d['miniception']:.6f} {d['oc']:.6f} {d['modmin']:.6f}"
                print(line, f"[{time.time() - t0:.0f}s]", flush=True); fh.write(line + "\n"); fh.flush()
