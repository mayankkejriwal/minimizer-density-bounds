# Closed-walk packing bound for forward sampling schemes.
#
# Fact (same proof as the published key lemma): take ANY closed walk of length p in the de Bruijn
# graph of order n = w+k, i.e. any circular string of length p read through a window of n
# characters. Then at least ceil(p/w) of its p contexts (counted with repetition) are charged.
# The published bounds use only the walks coming from rotating a context (p divides n).
#
# So if we put weights y_W >= 0 on closed walks such that every context carries total weight <= 1,
# then  (number of charged contexts) >= sum_W y_W * ceil(|W|/w).   This script finds the best
# weights by exact linear programming (rational simplex).
import sys, itertools
from fractions import Fraction as F
from bounds import g, gprime, simple
def necklaces(s, p):                       # aperiodic circular strings of length p, one per rotation class
    for t in itertools.product(range(s), repeat=p):
        if all(t <= t[i:]+t[:i] for i in range(1,p)) and all(t != t[i:]+t[:i] for i in range(1,p)):
            yield t
def columns(s, w, k, pmax):
    n = w+k; cols = []
    for p in range(1, pmax+1):
        for c in necklaces(s, p):
            cnt = {}
            for i in range(p):
                v = 0
                for j in range(n): v = v*s + c[(i+j) % p]
                cnt[v] = cnt.get(v, 0) + 1
            cols.append((p, c, cnt))
    return cols
def simplex(nrows, cols, obj):
    # maximise sum obj_j y_j  s.t.  sum_j A[i][j] y_j <= 1, y >= 0.  Dense tableau, Bland's rule.
    m = nrows; N = len(cols)
    T = [[F(0)]*(N+m+1) for _ in range(m)]
    for j,(p,c,cnt) in enumerate(cols):
        for v,a in cnt.items(): T[v][j] = F(a)
    for i in range(m): T[i][N+i] = F(1); T[i][-1] = F(1)
    z = [F(-o) for o in obj] + [F(0)]*(m+1)
    basis = [N+i for i in range(m)]
    while True:
        e = next((j for j in range(N+m) if z[j] < 0), None)
        if e is None: break
        r = None; best = None
        for i in range(m):
            if T[i][e] > 0:
                q = T[i][-1]/T[i][e]
                if best is None or q < best or (q == best and basis[i] < basis[r]): best = q; r = i
        piv = T[r][e]; T[r] = [x/piv for x in T[r]]
        for i in range(m):
            if i != r and T[i][e] != 0:
                f = T[i][e]; Tr = T[r]; Ti = T[i]
                T[i] = [a - f*b if b != 0 else a for a,b in zip(Ti,Tr)]
        if z[e] != 0:
            f = z[e]; z = [a - f*b if b != 0 else a for a,b in zip(z,T[r])]
        basis[r] = e
    y = {basis[i]: T[i][-1] for i in range(m) if basis[i] < N and T[i][-1] != 0}
    return z[-1], y
def run(s, w, k, pmax, show=False):
    n = w+k; cols = columns(s, w, k, pmax)
    obj = [-(-p//w) for p,c,cnt in cols]
    val, y = simplex(s**n, cols, obj)
    return val, y, cols
if __name__ == "__main__":
    cases = [(2,2,1,7),(2,2,2,8),(2,3,1,8),(2,3,2,10),(2,3,3,10),(2,4,1,9),(2,4,2,10),(3,2,1,6),(3,2,2,7)]
    print("s w k | contexts | published g' | closed-walk LP (walk length <= pmax) | rounded up | true optimum if known")
    known = {(2,2,1):6,(2,2,2):10,(2,3,1):9,(2,3,2):15,(2,4,1):14,(3,2,1):19,(3,2,2):51}
    for s,w,k,pmax in cases:
        val, y, cols = run(s,w,k,pmax)
        NC = s**(w+k); gp = gprime(s,w,k)*NC
        print(f"{s} {w} {k} | {NC} | {gp} | {val} = {float(val):.3f} (pmax {pmax}) | {-(-val.numerator//val.denominator)} | {known.get((s,w,k),'?')}")
        sys.stdout.flush()
