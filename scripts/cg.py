# Closed-walk bound at larger sizes, by cutting planes with symmetry reduction.
#   minimise sum_v x_v  subject to  x(W) >= ceil(|W|/w)  for closed walks W of length <= pmax, x >= 0.
# The value after ANY round is a valid lower bound on charged contexts (fewer constraints = relaxation),
# up to floating point. x is taken constant on orbits of (letter permutations) x (reversal), which loses
# nothing because the full constraint set is invariant.
# Usage: cg.py s w k pmax SECONDS
import sys, time, math, itertools
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from bounds import gprime
def orbits(s, n):
    NC = s**n
    v = np.arange(NC); dig = np.empty((NC, n), dtype=np.int64); t = v.copy()
    for i in range(n-1, -1, -1): dig[:, i] = t % s; t //= s
    pw = s ** np.arange(n-1, -1, -1)
    canon = v.copy()
    for perm in itertools.permutations(range(s)):
        pd = np.array(perm)[dig]
        canon = np.minimum(canon, pd @ pw); canon = np.minimum(canon, pd[:, ::-1] @ pw)
    reps, oid = np.unique(canon, return_inverse=True)
    return reps, oid
def price(x, sources, s, NC, pmax, w, chunk):
    PL = NC // s; out = []
    need = np.array([0] + [-(-p // w) for p in range(1, pmax+1)], dtype=float)
    for a in range(0, len(sources), chunk):
        S = sources[a:a+chunk]; m = len(S); ar = np.arange(m)
        D = np.full((m, NC), np.inf); D[ar, S] = 0.0
        best = np.full(m, 1e-7); bp = np.zeros(m, dtype=int)
        for p in range(1, pmax+1):
            D = np.repeat(D.reshape(m, s, PL).min(axis=1), s, axis=1) + x[None, :]
            viol = need[p] - D[ar, S]
            upd = viol > best; best[upd] = viol[upd]; bp[upd] = p
        for i in range(m):
            if bp[i]: out.append((best[i], int(S[i]), int(bp[i])))
    return out
def trace(x, src, p, s, NC):
    PL = NC // s; L = [np.full(NC, np.inf)]; L[0][src] = 0.0
    for t in range(1, p+1):
        L.append(np.repeat(L[-1].reshape(s, PL).min(axis=0), s) + x)
    walk = []; v = src
    for t in range(p, 0, -1):
        walk.append(v); preds = np.arange(s) * PL + v // s
        v = int(preds[np.argmin(L[t-1][preds])])
    assert v == src
    return walk
def run(s, w, k, pmax, tl, percut=400, quiet=False):
    n = w+k; NC = s**n; t0 = time.time()
    reps, oid = orbits(s, n); no = len(reps); size = np.bincount(oid, minlength=no).astype(float)
    rows = []; rhs = []; seen = set(); xo = np.zeros(no); val = 0.0; rnd = 0
    chunk = max(1, int(1.5e8 // NC))
    while True:
        rnd += 1
        cand = price(xo[oid], reps, s, NC, pmax, w, chunk)
        if not cand: status = "converged"; break
        cand.sort(reverse=True); added = 0
        for viol, src, p in cand:
            walk = trace(xo[oid], src, p, s, NC)
            cnt = np.bincount(oid[walk], minlength=no); key = (p, cnt.tobytes())
            if key in seen: continue
            seen.add(key); rows.append(cnt); rhs.append(-(-p // w)); added += 1
            if added >= percut: break
        if not added: status = "stalled"; break
        A = csr_matrix(np.array(rows, dtype=float))
        res = linprog(size, A_ub=-A, b_ub=-np.array(rhs, dtype=float), bounds=(0, None), method="highs")
        xo = res.x; val = res.fun
        if not quiet: print(f"  round {rnd}: {len(rows)} cuts, value {val:.4f}, worst violation {cand[0][0]:.4f} [{time.time()-t0:.0f}s]", flush=True)
        if time.time() - t0 > tl: status = "time limit"; break
    return val, NC, no, len(rows), status, time.time()-t0, rows, rhs, xo, oid
if __name__ == "__main__":
    s, w, k, pmax, tl = map(int, sys.argv[1:6])
    val, NC, no, nc, status, t, *_ = run(s, w, k, pmax, tl)
    gp = float(gprime(s, w, k) * NC)
    print(f"{s} {w} {k} | contexts {NC} orbits {no} | g' {gp:.2f} | closed-walk (len<={pmax}) {val:.3f} | gain {val-gp:+.2f} = {100*(val-gp)/gp:+.2f}% | density {val/NC:.5f} vs {gp/NC:.5f} | {status}, {nc} cuts [{t:.0f}s]", flush=True)
