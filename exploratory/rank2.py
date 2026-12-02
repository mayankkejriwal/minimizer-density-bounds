# Are the local cuts one more round of "combine and round up"?  For each violated union S found by local.py,
# compare h(S) with ceil of the LP on S that uses only closed walks inside S (rounded) and walks of w contexts.
import sys, math, io, contextlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
import local
from walklp2 import necklaces
s,w,k,pmax,tl = map(int, sys.argv[1:6]); n=w+k; NC=s**n; PL=NC//s
with contextlib.redirect_stdout(io.StringIO()): val, ls = local.main(s,w,k,pmax,tl)
cyc=[local.ctxs(c,n,s) for p in range(1,pmax+1) for c in necklaces(s,p)]
ok=0; bad=[]; smallest=None
for S,hv in ls:
    Sset=set(S); idx={v:i for i,v in enumerate(S)}; rows=[]; rhs=[]
    for c in cyc:
        if set(c)<=Sset: rows.append(np.bincount([idx[v] for v in c],minlength=len(S)).astype(float)); rhs.append(-(-len(c)//w))
    def ext(path):
        if len(path)==w:
            r=np.zeros(len(S)); r[[idx[v] for v in set(path)]]=1; rows.append(r); rhs.append(1); return
        for y in range(s):
            u=(path[-1]%PL)*s+y
            if u in idx: ext(path+[u])
    for v in S: ext([v])
    res=linprog(np.ones(len(S)),A_ub=-np.array(rows),b_ub=-np.array(rhs,dtype=float),bounds=(0,None),method="highs")
    if math.ceil(res.fun-1e-7)>=hv: ok+=1
    else: bad.append((len(S),hv,res.fun))
    if smallest is None or len(S)<len(smallest[0]): smallest=(S,hv,res.fun)
print(f"{s} {w} {k}: final value {val:.4f}; {len(ls)} local cuts; {ok} are a single extra rounding step, {len(bad)} are not {bad[:5]}")
S,hv,lp=smallest
def st(v):
    d=[]
    for _ in range(n): d.append(v%s); v//=s
    return ''.join(map(str,d[::-1]))
print("smallest:", [st(v) for v in S], "needs", hv, "; LP inside it", round(lp,4))
