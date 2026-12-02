# Local cuts: for a set S of contexts, any charged set must contain at least h(S) members of S, where
# h(S) = fewest vertices of S meeting every walk of w consecutive contexts that stays inside S.
# Candidates S: unions of two (or three) intersecting closed walks that are tight in the current LP.
# Usage: local.py s w k pmax SECONDS
import sys, time, math, itertools
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from walklp2 import necklaces
def ctxs(c, n, s):
    p=len(c); out=[]
    for i in range(p):
        v=0
        for t in range(n): v=v*s+c[(i+t)%p]
        out.append(v)
    return out
def h(S, s, w, n, NC):
    S=sorted(S); idx={v:i for i,v in enumerate(S)}; PL=NC//s
    walks=set()
    def ext(path):
        if len(path)==w: walks.add(frozenset(path)); return
        v=path[-1]
        for y in range(s):
            u=(v%PL)*s+y
            if u in idx: ext(path+[u])
    for v in S: ext([v])
    walks=[wk for wk in walks if not any(o<wk for o in walks)] if len(walks)<400 else list(walks)
    if not walks: return 0
    r=[];c=[]
    for i,wk in enumerate(walks):
        for v in wk: r.append(i); c.append(idx[v])
    A=csr_matrix((np.ones(len(r)),(r,c)),shape=(len(walks),len(S)))
    res=milp(np.ones(len(S)),constraints=LinearConstraint(A,1,np.inf),integrality=np.ones(len(S)),bounds=Bounds(0,1))
    return int(round(res.fun))
def main(s,w,k,pmax,tl):
    n=w+k; NC=s**n; t0=time.time()
    cyc=[]; 
    for p in range(1,pmax+1):
        for c in necklaces(s,p): cyc.append(ctxs(c,n,s))
    rows=[np.bincount(c,minlength=NC).astype(float) for c in cyc]; rhs=[-(-len(c)//w) for c in cyc]
    # window inequalities themselves (every walk of w consecutive contexts), as sets
    PLq=NC//s; wseen=set()
    def _ext(path):
        if len(path)==w: wseen.add(frozenset(path)); return
        for y in range(s): _ext(path+[(path[-1]%PLq)*s+y])
    for v in range(NC): _ext([v])
    for S in wseen:
        r=np.zeros(NC); r[list(S)]=1; rows.append(r); rhs.append(1); cyc.append(list(S))
    kinds=['cycle']*len(rows); sets=[frozenset(c) for c in cyc]; localsets=[]
    seen=set()
    while True:
        A=csr_matrix(np.array(rows)); 
        res=linprog(np.ones(NC),A_ub=-A,b_ub=-np.array(rhs,dtype=float),bounds=(0,None),method="highs")
        x=res.x; val=res.fun; slack=A@x-np.array(rhs)
        print(f"  LP value {val:.4f} with {len(rows)-len(cyc)} local cuts [{time.time()-t0:.0f}s]",flush=True)
        if time.time()-t0>tl: break
        tight=[i for i in range(len(rows)) if slack[i]<1e-7]
        tight.sort(key=lambda i:len(sets[i]))
        found=0; tried=0
        for a,b in itertools.combinations(tight,2):
            Sa,Sb=sets[a],sets[b]
            if not (Sa&Sb): continue
            S=Sa|Sb
            if len(S)>26 or S in seen: continue
            seen.add(S); xs=sum(x[v] for v in S)
            if abs(xs-round(xs))<1e-6 and False: continue
            tried+=1; hv=h(S,s,w,n,NC)
            if hv>xs+1e-6:
                r=np.zeros(NC); r[list(S)]=1; rows.append(r); rhs.append(hv); sets.append(S); kinds.append('local'); localsets.append((sorted(S),hv)); found+=1
                if found>=40: break
            if time.time()-t0>tl: break
        print(f"    tried {tried} unions, {found} violated",flush=True)
        if not found: break
    return val, localsets
if __name__=="__main__":
    s,w,k,pmax,tl=map(int,sys.argv[1:6])
    val,ls=main(s,w,k,pmax,tl)
    print(f"{s} {w} {k} | value {val:.4f} -> {math.ceil(val-1e-6)} | {len(ls)} local cuts; sizes {sorted(set((len(S),hv) for S,hv in ls))}")
