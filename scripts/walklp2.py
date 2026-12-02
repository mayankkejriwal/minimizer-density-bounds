# Closed-walk packing bound via a real LP solver (HiGHS through SciPy).
# maximise sum_W y_W * ceil(|W|/w)  subject to  every context carries weight <= 1,  y >= 0,
# where W ranges over aperiodic circular strings of length <= pmax.
import sys, time, math
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog
from bounds import gprime, g
def necklaces(s, p):
    # aperiodic necklaces of length p via the standard FKM algorithm
    a = [0]*(p+1); out = []
    def gen(t, per):
        if t > p:
            if per == p: out.append(tuple(a[1:]))
        else:
            a[t] = a[t-per]; gen(t+1, per)
            for j in range(a[t-per]+1, s):
                a[t] = j; gen(t+1, t)
    gen(1, 1); return out
def run(s, w, k, pmax):
    n = w+k; NC = s**n
    rows=[]; cols=[]; data=[]; obj=[]; j=0
    for p in range(1, pmax+1):
        for c in necklaces(s, p):
            cnt = {}
            for i in range(p):
                v = 0
                for t in range(n): v = v*s + c[(i+t) % p]
                cnt[v] = cnt.get(v, 0) + 1
            for v,a in cnt.items(): rows.append(v); cols.append(j); data.append(a)
            obj.append(-(-p//w)); j += 1
    A = csc_matrix((data,(rows,cols)), shape=(NC,j))
    res = linprog(-np.array(obj,dtype=float), A_ub=A, b_ub=np.ones(NC), bounds=(0,None), method="highs")
    return -res.fun, j, res.status
if __name__ == "__main__":
    cases = [(2,3,2,14),(2,4,2,14),(2,4,3,14),(2,5,2,14),(2,5,3,14),(2,5,4,14),(2,6,2,14),(2,6,3,14),(2,3,3,14),(2,3,4,14),(2,3,5,14),(2,4,4,14),
             (3,2,2,9),(3,3,2,9),(3,3,3,9),(3,4,2,9),(3,2,4,9),
             (4,2,2,8),(4,3,2,8),(4,2,4,8),(4,3,3,8),(4,4,2,8)]
    known = {(2,3,2):15,(3,2,2):51}
    print("s w k | contexts | published g' (rounded up) | closed-walk LP value -> rounded up | gain | walks used (pmax)")
    for s,w,k,pmax in cases:
        t0=time.time(); NC=s**(w+k); gp=float(gprime(s,w,k)*NC)
        val,ncols,st = run(s,w,k,pmax)
        lpb=math.ceil(val-1e-6); gpb=math.ceil(gp-1e-9)
        print(f"{s} {w} {k} | {NC} | {gp:.2f} ({gpb}) | {val:.3f} -> {lpb} | {lpb-gpb:+d} | {ncols} ({pmax})  [{time.time()-t0:.0f}s]{'  true optimum '+str(known[(s,w,k)]) if (s,w,k) in known else ''}")
        sys.stdout.flush()
