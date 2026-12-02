#!/usr/bin/env python3
"""Regenerate every number, table and figure data file of the paper.

    python3 scripts/reproduce.py [--long] [--lean] [--fetch-optima] [--fetch-genomes]

Steps (each is timed and logged to results/reproduce_<date>.txt):
  1. Certified cycle packing values                      (Table S1; packing columns of Table 1)
  2. Limit of Theorem 6 by enumeration, and epsilon      (Table 1, Table S1, Fig. S1)
  3. DNA instances with cycles generated on demand       (Table S2)
  4. Minimum universal hitting sets                      (tau in Table 1)   [--long adds (3,3,2), ~40 min]
  5. Data for Fig. 2 (needs the optima of Kille et al.)  (Fig. 2)
  6. Simulation of four published schemes                (Fig. 3)
  7. Table 2
  8. Lean: check every file                              (Lean columns of Table 1) [--lean, ~15 min]
  9. The four schemes on genomic sequences               (Table 3)  [needs genomes/, see below]

Step 5 reads the optimal densities published by Kille et al. in
https://github.com/treangenlab/sampling-scheme-analysis (directory fwd/dens). They are not
redistributed here. Either clone that repository and pass its fwd/dens directory with
--optima-dir, or pass --fetch-optima to download the files needed. The files are Python pickles;
this script never unpickles them and only reads the integers they contain.

Step 9 reads three FASTA files from genomes/ (NC_060948.1.fa, NC_060945.1.fa, NC_000913.3.fa: human
chromosomes Y and 21 of T2T-CHM13v2.0 and E. coli K-12 MG1655). They are not redistributed here.
Pass --fetch-genomes to download them from the NCBI Nucleotide database (about 115 MB), or place
them there yourself. The step is skipped when the files are absent. It needs about 6 GB of memory.
"""
import argparse, datetime, io, contextlib, json, math, os, platform, subprocess, sys, time, itertools, urllib.request
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
import scipy
from bounds import gprime
from certify import build, exact_value
import ceiling, cg, diag, schemes

ap = argparse.ArgumentParser()
ap.add_argument("--long", action="store_true"); ap.add_argument("--lean", action="store_true")
ap.add_argument("--fetch-optima", action="store_true"); ap.add_argument("--optima-dir", default=os.path.join(ROOT, "results", "kille_optima"))
ap.add_argument("--sim-length", type=int, default=2_000_000); ap.add_argument("--fetch-genomes", action="store_true")
args = ap.parse_args()
RES = os.path.join(ROOT, "results"); DATA = os.path.join(ROOT, "figure_data"); os.makedirs(RES, exist_ok=True); os.makedirs(DATA, exist_ok=True)
log = open(os.path.join(RES, f"reproduce_{datetime.date.today().isoformat()}.txt"), "w")
def say(*a):
    line = " ".join(str(x) for x in a); print(line, flush=True); log.write(line + "\n"); log.flush()
def sh(cmd): return subprocess.run(cmd, shell=True, capture_output=True, text=True).stdout.strip()
T0 = time.time()
say("# Environment"); say("date", datetime.datetime.now().isoformat(timespec="seconds"))
say("machine", platform.platform(), "|", sh("sysctl -n machdep.cpu.brand_string 2>/dev/null") or platform.processor())
say("python", platform.python_version(), "| scipy", scipy.__version__, "| numpy", np.__version__)

CASES = [(2,3,2,14),(2,4,2,14),(2,4,3,14),(2,5,2,14),(2,5,3,14),(2,5,4,14),(2,6,2,14),(2,6,3,14),(2,3,5,14),
         (3,2,2,9),(3,3,2,9),(3,3,3,9),(3,4,2,9),(3,2,4,9),(4,2,2,8),(4,3,2,8),(4,2,4,8),(4,3,3,8)]

# ---- 1. certified packing values ------------------------------------------------------------------
say("\n# 1. Certified cycle packing bound (Table S1)")
say("s w k | contexts | g' | exact packing value | bound | gain % | max cycle length | seconds")
stored = json.load(open(os.path.join(ROOT, "certificates", "packing_certificates.json"))); mismatch = 0
for s, w, k, pmax in CASES:
    t = time.time(); NC, walks, A, obj = build(s, w, k, pmax)
    res = linprog(-obj, A_ub=A, b_ub=np.ones(NC), bounds=(0, None), method="highs")
    y = [F(float(v)).limit_denominator(5040) if v > 1e-9 else F(0) for v in res.x]
    val, _ = exact_value(NC, walks, y, w)          # rescales by the largest load, then exact value
    bound = math.ceil(val); gp = math.ceil(float(gprime(s, w, k) * NC) - 1e-9)
    if stored[f"{s},{w},{k}"]["certified_bound"] != bound: mismatch += 1
    say(f"{s} {w} {k} | {NC} | {gp} | {float(val):.4f} | {bound} | {100*(bound-gp)/gp:.1f} | {pmax} | {time.time()-t:.1f}")
say("bounds differing from certificates/packing_certificates.json:", mismatch)
for (s, w, k) in [(2,3,3),(2,4,4)]:
    val, NC, *_ = cg.run(s, w, k, 24, 300, quiet=True)
    say(f"{s} {w} {k} | no gain: packing with cycles <= 24 is {val:.3f}, g' is {float(gprime(s,w,k)*NC):.3f}")

# ---- 2. limit ------------------------------------------------------------------------------------------
say("\n# 2. Limit of Theorem 6 (sum of prices), by enumeration")
for s, w, k, _ in CASES + [(2,3,3,0),(2,4,4,0)]:
    c, tot = ceiling.brute(s, w, k); say(f"{s} {w} {k} | {float(tot):.2f} | rounded up {math.ceil(tot)}")
best = lambda lo: max((ceiling.estimate(4, w, k)[1], w, k) for w in range(2, 60) for k in range(1, 60) if w + k >= lo)
for lo in (12, 20):
    e, w, k = best(lo); say(f"sigma=4, w,k<60, w+k>={lo}: max epsilon = {100*e:.2f}% at (w,k)=({w},{k})")

# ---- 3. DNA on demand ----------------------------------------------------------------------------------
say("\n# 3. DNA alphabet, cycles generated on demand, floating point (Table S2)")
for (w, k, pmax, tl) in [(2,2,8,120),(3,2,10,300),(4,2,16,600),(5,2,14,1200),(3,3,12,300),(4,3,14,900),(2,4,12,300)]:
    t = time.time(); val, NC, no, nc, status, *_ = cg.run(4, w, k, pmax, tl, quiet=True); gp = float(gprime(4, w, k) * NC)
    say(f"4 {w} {k} | {NC} | g' {gp:.1f} | packing {val:.2f} | gain {100*(val-gp)/gp:+.2f}% | cycles <= {pmax} | {status} | {time.time()-t:.0f} s")

# ---- 4. minimum universal hitting sets ------------------------------------------------------------------
say("\n# 4. Minimum (w, w+k)-UHS by integer programming (tau in Table 1)")
tcases = [(2,3,2,60),(2,3,3,60),(2,4,2,60),(2,4,3,120),(2,5,2,300),(2,3,5,300),(3,2,2,300),(4,2,2,600)]
if args.long: tcases.append((3,3,2,7200))
for (s, w, k, tl) in tcases:
    lpv, ip, lb, st, t, x = diag.run(s, w, k, tl)
    say(f"{s} {w} {k} | best {round(ip)} | proved >= {lb:.2f} | {'optimal' if st == 0 else 'NOT proved'} | {t:.0f} s")
U = set(json.load(open(os.path.join(ROOT, "certificates", "uhs_2_4_4.json")))); bad = 0
for tt in itertools.product(range(2), repeat=8 + 4 - 1):
    hit = False
    for i in range(4):
        v = 0
        for ch in tt[i:i+8]: v = v * 2 + ch
        if v in U: hit = True; break
    bad += (not hit)
say(f"2 4 4 | stored UHS certificates/uhs_2_4_4.json has size {len(U)}; walks not hit: {bad}")

# ---- 5. Fig. 2 data ----------------------------------------------------------------------------------------
say("\n# 5. Data for Fig. 2 and Fig. S1")
need = [(2,w,k) for w in (3,4,5,6) for k in range(1, 11-w)] + [(3,2,k) for k in range(1,6)] + [(4,2,k) for k in range(1,5)]
if args.fetch_optima:
    os.makedirs(args.optima_dir, exist_ok=True)
    for (s, w, k) in need:
        name = f"w{w}-k{k}-s{s}.pck"; dst = os.path.join(args.optima_dir, name)
        if os.path.exists(dst): continue
        try: urllib.request.urlretrieve("https://raw.githubusercontent.com/treangenlab/sampling-scheme-analysis/main/fwd/dens/" + name, dst)
        except Exception as e: pass                                   # not every instance was solved to optimality
if os.path.isdir(args.optima_dir) and os.listdir(args.optima_dir):
    r = subprocess.run([sys.executable, os.path.join(HERE, "figdata.py"), args.optima_dir, DATA], capture_output=True, text=True, cwd=HERE)
    say(r.stdout.strip()[-2500:]);  say(r.stderr.strip()[-500:])
else:
    say("SKIPPED: no optima directory. Use --fetch-optima or --optima-dir (see the docstring).")

# ---- 6. simulation ----------------------------------------------------------------------------------------
say(f"\n# 6. Simulated schemes on {args.sim_length} random DNA characters (Fig. 3)")
t = time.time()
subprocess.run([sys.executable, os.path.join(HERE, "schemes.py"), str(args.sim_length), DATA, "5", "12", "19"], capture_output=True, text=True, cwd=HERE)
viol = 0
for w in (5, 12, 19):
    S = [l.split() for l in open(os.path.join(DATA, f"schemes_s4_w{w}.dat")).read().split("\n")[1:] if l]
    with open(os.path.join(DATA, f"gap_s4_w{w}.dat"), "w") as fh:
        fh.write("k best gap eps\n")
        for row in S:
            k = int(row[0]); b = min(map(float, row[1:])); gp = float(gprime(4, w, k)); c, e = ceiling.estimate(4, w, k)
            lim = max(gp, float(c) * (1 + e)); viol += (b < gp)
            fh.write(f"{k} {b:.6f} {max(100*(b-gp)/gp, 1e-3):.5f} {max(100*(lim-gp)/gp, 1e-4):.6f}\n")
    rows = [l.split() for l in open(os.path.join(DATA, f"gap_s4_w{w}.dat")).read().split("\n")[1:] if l]
    r5 = [r for r in rows if int(r[0]) >= 5]
    say(f"w={w}: for 5<=k<=40 gap {min(float(r[2]) for r in r5):.2f}%..{max(float(r[2]) for r in r5):.2f}% | max epsilon {max(float(r[3]) for r in r5):.2f}% | min gap/epsilon {min(float(r[2])/float(r[3]) for r in r5):.2f}")
say("measured densities below the lower bound:", viol, f"| {time.time()-t:.0f} s")

# ---- 7. Table 2 ---------------------------------------------------------------------------------------------
say("\n# 7. Table 2")
rng = np.random.default_rng(2026); seq = rng.integers(0, 4, size=args.sim_length, dtype=np.uint8)
for name, (w, k) in [("Kraken2", (5,31)), ("SSHash", (12,20)), ("minimap2 hifi", (19,19)), ("", (10,15)), ("", (24,8)), ("", (9,3))]:
    d = {"random minimizer": schemes.random_min(seq, w, k), "miniception": schemes.syncmer_min(seq, w, k, max(4, k-w), 'C'),
         "open-closed": schemes.syncmer_min(seq, w, k, 4, 'OC'), "mod-minimizer": schemes.mod_min(seq, w, k)}
    b = min(d, key=d.get); gp = float(gprime(4, w, k)); c, e = ceiling.estimate(4, w, k); gap = (d[b] - gp) / gp
    say(f"{name} ({w},{k}) | g' {gp:.5f} | limit {float(c)*(1+e):.5f} | best {b} {d[b]:.4f} | gap {100*gap:.1f}% | max gain {100*e:.4f}% | share {100*e/gap:.3f}%")

# ---- 8. Lean -------------------------------------------------------------------------------------------------
if args.lean:
    say("\n# 8. Lean: lake build in lean/ (first run downloads Mathlib; see README)")
    t = time.time(); r = subprocess.run("lake build", shell=True, capture_output=True, text=True, cwd=os.path.join(ROOT, "lean"))
    out = (r.stdout + r.stderr)
    say("exit", r.returncode, f"| {time.time()-t:.0f} s |", "sorryAx" in out and "PROBLEM: sorryAx found" or "no sorry")
    for l in out.splitlines():
        if "depends on axioms" in l: say("  ", l.split("info: ")[-1])
# ---- 9. genomic sequences ---------------------------------------------------------------------------------
say("\n# 9. The four schemes on genomic sequences (Table 3)")
GEN = os.path.join(ROOT, "genomes"); ACC = ["NC_060948.1", "NC_060945.1", "NC_000913.3"]
if args.fetch_genomes:
    os.makedirs(GEN, exist_ok=True)
    for a in ACC:
        p = os.path.join(GEN, a + ".fa")
        if not os.path.exists(p):
            urllib.request.urlretrieve(f"https://eutils.ncbi.nlm.nih.gov/entrez/eutils/efetch.fcgi?db=nuccore&id={a}&rettype=fasta&retmode=text", p)
have = [os.path.join(GEN, a + ".fa") for a in ACC if os.path.exists(os.path.join(GEN, a + ".fa"))]
if have:
    t = time.time(); out = os.path.join(RES, "realdata.txt")
    subprocess.run([sys.executable, os.path.join(HERE, "realdata.py"), out] + have, capture_output=True, text=True, cwd=HERE)
    for l in open(out).read().splitlines(): say("  ", l)
    say(f"{time.time()-t:.0f} s")
else:
    say("SKIPPED: no files in genomes/. Use --fetch-genomes (see the docstring).")
say(f"\ndone in {time.time()-T0:.0f} s")
