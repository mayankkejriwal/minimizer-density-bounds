# Exact certificates for the closed-walk bound, plus true optima of forward schemes.
#
# 1. Solve the packing LP in floating point, round the weights to fractions, rescale so that
#    every context carries weight at most 1 EXACTLY, and recompute the objective EXACTLY.
#    The result is a rigorous lower bound that does not depend on trusting the solver.
# 2. Solve the same problem with 0/1 weights (vertex-disjoint walks): these packings are the
#    ones the Lean theorem `walk_packing_bound` can check directly.
# 3. True minimum over forward schemes by integer programming, where it finishes.
import sys, json, math, time
import numpy as np
from fractions import Fraction as F
from scipy.sparse import csc_matrix, lil_matrix
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from walklp2 import necklaces
from bounds import gprime
def build(s, w, k, pmax):
    n = w+k; NC = s**n; walks = []; rows=[]; cols=[]; data=[]
    for p in range(1, pmax+1):
        for c in necklaces(s, p):
            cnt = {}
            for i in range(p):
                v = 0
                for t in range(n): v = v*s + c[(i+t) % p]
                cnt[v] = cnt.get(v, 0) + 1
            j = len(walks); walks.append((c, cnt))
            for v,a in cnt.items(): rows.append(v); cols.append(j); data.append(a)
    A = csc_matrix((data,(rows,cols)), shape=(NC,len(walks)))
    obj = np.array([-(-len(c)//w) for c,_ in walks], dtype=float)
    return NC, walks, A, obj
def exact_value(NC, walks, y, w):
    load = [F(0)]*NC
    for (c,cnt),yy in zip(walks,y):
        if yy:
            for v,a in cnt.items(): load[v] += yy*a
    m = max(load)
    scale = F(1) if m <= 1 else 1/m
    val = sum(yy*scale*(-(-len(c)//w)) for (c,cnt),yy in zip(walks,y) if yy)
    return val, m
def forward_opt(s, w, k, tlimit):
    n = w+k; NW = s**(n-1); NC = s**n
    nv = NW*w + NC
    cons=[]; lo=[]; hi=[]
    def add(coefs, l, h):
        cons.append(coefs); lo.append(l); hi.append(h)
    for W in range(NW): add({W*w+a:1 for a in range(w)}, 1, 1)
    for c in range(NC):
        L = c // s; R = c % NW
        for a in range(w):
            for b in range(w):
                if a > b+1:
                    add({L*w+a:1, R*w+b:1} if (L,a)!=(R,b) else {L*w+a:2}, -np.inf, 1)
                elif b+1 != a:
                    d = {NW*w+c:-1}
                    d[L*w+a] = d.get(L*w+a,0)+1; d[R*w+b] = d.get(R*w+b,0)+1
                    add(d, -np.inf, 1)
    M = lil_matrix((len(cons), nv))
    for i,d in enumerate(cons):
        for j,v in d.items(): M[i,j] = v
    cvec = np.zeros(nv); cvec[NW*w:] = 1
    res = milp(cvec, constraints=LinearConstraint(M.tocsc(), lo, hi), integrality=np.ones(nv),
               bounds=Bounds(0,1), options={"time_limit": tlimit})
    if res.status == 0: return round(res.fun), True
    return (round(res.fun) if res.x is not None else None), False
if __name__ == "__main__":
    cases = [(2,3,2,14),(2,4,2,14),(2,4,3,14),(2,5,2,14),(2,5,3,14),(2,5,4,14),(2,6,2,14),(2,6,3,14),(2,3,5,14),
             (3,2,2,9),(3,3,2,9),(3,3,3,9),(3,4,2,9),(3,2,4,9),(4,2,2,8),(4,3,2,8),(4,2,4,8),(4,3,3,8)]
    certs = {}
    print("s w k | contexts | published g' | certified closed-walk bound (exact value) | best disjoint packing | true optimum (forward schemes)")
    for s,w,k,pmax in cases:
        NC, walks, A, obj = build(s,w,k,pmax)
        res = linprog(-obj, A_ub=A, b_ub=np.ones(NC), bounds=(0,None), method="highs")
        y = [F(float(v)).limit_denominator(5040) if v > 1e-9 else F(0) for v in res.x]
        val, m = exact_value(NC, walks, y, w)
        bound = math.ceil(val)
        # integral packing
        ires = milp(-obj, constraints=LinearConstraint(A, -np.inf, np.ones(NC)), integrality=np.ones(len(walks)),
                    bounds=Bounds(0,1), options={"time_limit": 120})
        ival = None; chosen = None
        if ires.x is not None:
            chosen = [walks[j][0] for j in range(len(walks)) if ires.x[j] > 0.5]
            yi = [F(1) if ires.x[j] > 0.5 else F(0) for j in range(len(walks))]
            iv, im = exact_value(NC, walks, yi, w); assert im <= 1; ival = int(iv)
        topt, proved = forward_opt(s,w,k,120) if NC <= 300 else (None, False)
        gp = math.ceil(float(gprime(s,w,k)*NC) - 1e-9)
        certs[f"{s},{w},{k}"] = {"contexts": NC, "published": gp, "certified_value": str(val), "certified_bound": bound,
            "weights": [("".join(map(str,c)), str(yy)) for (c,_),yy in zip(walks,y) if yy],
            "disjoint_value": ival, "disjoint_walks": ["".join(map(str,c)) for c in chosen] if chosen else None,
            "true_optimum": topt, "true_optimum_proved": proved}
        tstr = "not attempted" if topt is None and NC > 300 else (f"{topt}" + ("" if proved else " (best found, not proved optimal)"))
        print(f"{s} {w} {k} | {NC} | {gp} | {bound} ({val} ≈ {float(val):.3f}) | {ival}{'' if ires.status==0 else ' (not proved best)'} | {tstr}")
        sys.stdout.flush()
    json.dump(certs, open(sys.argv[1] if len(sys.argv) > 1 else "packing_certificates.json","w"), indent=1)
