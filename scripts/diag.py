# Diagnostic: is the gap between the closed-walk bound and the true optimum a rounding gap?
# Integer program: fewest contexts (n-mers, n=w+k) meeting every walk of w consecutive contexts.
# Every scheme's charged set is such a set, so this is a lower bound on charged contexts.
import sys, time, itertools
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import milp, LinearConstraint, Bounds, linprog
def build(s, w, k):
    n = w+k; NC = s**n; L = n+w-1
    rows=[]; cols=[]; seen=set(); r=0
    for t in itertools.product(range(s), repeat=L):
        vs = set()
        for i in range(w):
            v=0
            for x in t[i:i+n]: v=v*s+x
            vs.add(v)
        key = frozenset(vs)
        if key in seen: continue
        seen.add(key)
        for v in vs: rows.append(r); cols.append(v)
        r+=1
    A = csr_matrix((np.ones(len(rows)),(rows,cols)), shape=(r,NC))
    return A, NC
def run(s,w,k,tl):
    A,NC = build(s,w,k); t0=time.time()
    lp = linprog(np.ones(NC), A_ub=-A, b_ub=-np.ones(A.shape[0]), bounds=(0,1), method="highs")
    res = milp(np.ones(NC), constraints=LinearConstraint(A, 1, np.inf), integrality=np.ones(NC), bounds=Bounds(0,1), options={"time_limit":tl})
    lb = getattr(res,'mip_dual_bound',None)
    return lp.fun, res.fun, lb, res.status, time.time()-t0, (res.x if res.x is not None else None)
if __name__=="__main__":
    cases=[tuple(map(int,a.split(','))) for a in sys.argv[2:]]; tl=int(sys.argv[1])
    for s,w,k in cases:
        lpv, ip, lb, st, t, x = run(s,w,k,tl)
        print(f"{s} {w} {k} | path LP {lpv:.3f} | integer path-hitting: best {ip} dual bound {lb} status {st} [{t:.0f}s]", flush=True)
