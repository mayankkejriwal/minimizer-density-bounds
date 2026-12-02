# Data for the multi-panel figures of the Bioinformatics draft.
#  fig2: for small (sigma, w) and all k with sigma^(w+k) small: g', cycle packing bound (cg.py, float),
#        limit of Theorem 6, and the ILP optimum of Kille et al. where their repository has one.
#  fig3: for sigma = 4 and w in {5, 12, 19}: g', limit, 1/w and 2/(w+1) as functions of k.
import sys, os, io, contextlib, pickletools, math, glob
from fractions import Fraction as F
from bounds import gprime
import cg
with contextlib.redirect_stdout(io.StringIO()):
    import ceiling
DENS = sys.argv[1]; OUT = sys.argv[2]; os.makedirs(OUT, exist_ok=True)
def read_fraction(path):
    # read a pickled Fraction WITHOUT unpickling: collect the integer/str opcodes
    vals = []
    for op, arg, pos in pickletools.genops(open(path, 'rb').read()):
        if op.name in ('BININT', 'BININT1', 'BININT2', 'LONG1', 'LONG', 'INT') : vals.append(int(arg))
        if op.name in ('SHORT_BINUNICODE', 'BINUNICODE', 'UNICODE') and '/' in str(arg): 
            a, b = str(arg).split('/'); return F(int(a), int(b))
    if len(vals) >= 2: return F(vals[-2], vals[-1])
    if len(vals) == 1: return F(vals[0])
    return None
opt = {}
for f in glob.glob(os.path.join(DENS, 'w*-k*-s*.pck')):
    b = os.path.basename(f)[:-4].split('-'); w, k, s = int(b[0][1:]), int(b[1][1:]), int(b[2][1:])
    try: opt[(s, w, k)] = read_fraction(f)
    except Exception as e: print('could not read', f, e)
print(len(opt), 'optima read; e.g.', {k: str(v) for k, v in list(opt.items())[:4]})
for chk, val in {(2,3,2): F(15,32), (4,2,2): F(159,256), (3,2,2): F(51,81), (2,3,3): F(29,64)}.items():
    assert opt.get(chk) == val, (chk, opt.get(chk))
panels = [(2,3,10),(2,4,10),(2,5,10),(2,6,10),(3,2,7),(4,2,6)]
for s, w, lmax in panels:
    with open(os.path.join(OUT, f'small_s{s}_w{w}.dat'), 'w') as fh:
        fh.write('k gp pack limit opt\n')
        for k in range(1, lmax - w + 1):
            NC = s**(w+k); gp = gprime(s, w, k)
            val, _, _, _, status, t, *_ = cg.run(s, w, k, 2*(w+k), 240, quiet=True)
            pack = max(float(gp), val / NC)
            c, tot = ceiling.brute(s, w, k)
            o = opt.get((s, w, k))
            fh.write(f"{k} {float(gp):.6f} {pack:.6f} {float(tot)/NC:.6f} {'nan' if o is None else f'{float(o):.6f}'}\n"); fh.flush()
            print(s, w, k, f"gp {float(gp)*NC:.2f} pack {val:.2f} ({status}, {t:.0f}s) limit {float(tot):.2f} opt {None if o is None else o*NC}", flush=True)
for w in (5, 12, 19):
    with open(os.path.join(OUT, f'prac_s4_w{w}.dat'), 'w') as fh:
        fh.write('k gp limit triv rand\n')
        for k in range(1, 41):
            c, e = ceiling.estimate(4, w, k)
            gp = float(gprime(4, w, k)); lim = max(gp, float(c)*(1+e))
            fh.write(f"{k} {gp:.6f} {lim:.6f} {1/w:.6f} {2/(w+1):.6f}\n")
for k in (2,3,5,9,15,31):
    with open(os.path.join(OUT, f'eps_s4_k{k}.dat'), 'w') as fh:
        for w in range(2, 41):
            c, e = ceiling.estimate(4, w, k); fh.write(f"{w} {100*e:.5f}\n")
print('done')
