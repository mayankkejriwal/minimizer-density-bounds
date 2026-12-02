# Densities of the four re-implemented sampling schemes on real genomic sequences.
# Each FASTA file is read, converted to upper case, and every character other than A, C, G, T is removed
# (the convention of Kille et al. 2024). The remaining sequence is treated as one string.
# Usage: realdata.py OUTFILE FASTA1 FASTA2 ...        [parameters: the (w,k) pairs of Table 2]
#        realdata.py --curves OUTDIR TAG FASTA [w ...]  [default w = 5, 12, 19 and k = 1..40, written to OUTDIR/real_TAG_w<w>.dat]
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
    for w in (list(map(int, sys.argv[5:])) or [5, 12, 19]):
        with open(os.path.join(out, f"real_{tag}_w{w}.dat"), 'w') as fh:
            fh.write('k random miniception oc modmin\n')
            for k in range(1, 41):
                d = run(seq, w, k)
                fh.write(f"{k} {d['random']:.6f} {d['miniception']:.6f} {d['oc']:.6f} {d['modmin']:.6f}\n"); fh.flush()
                print(tag, w, k, flush=True)
elif __name__ == "__main__" and sys.argv[1] == "--merge":
    # realdata.py --merge DATADIR: best-of-four density on the random sequence and on each genome, for Fig. S2
    import os
    from bounds import gprime
    D = sys.argv[2]
    def best(name):
        rows = [l.split() for l in open(os.path.join(D, name)).read().split("\n")[1:] if l]
        return {int(r[0]): min(map(float, r[1:])) for r in rows}
    for w in (5, 12, 19):
        R = best(f"schemes_s4_w{w}.dat"); G = [best(f"real_{t}_w{w}.dat") for t in ("chrY", "chr21", "ecoli")]
        with open(os.path.join(D, f"realcmp_s4_w{w}.dat"), "w") as fh:
            fh.write("k gp random chrY chr21 ecoli dY d21 dE\n")
            for k in range(1, 41):
                g = [x[k] for x in G]
                fh.write(f"{k} {float(gprime(4, w, k)):.6f} {R[k]:.6f} " + " ".join(f"{x:.6f}" for x in g) + " " + " ".join(f"{100*(x/R[k]-1):.4f}" for x in g) + "\n")
            print(w, "largest |difference| %", max(abs(100*(x[k]/R[k]-1)) for x in G for k in range(1, 41)), "below g':", sum(x[k] < float(gprime(4, w, k)) for x in G for k in range(1, 41)))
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
