# Zigzag-walk cuts for FORWARD schemes.
# Variables x_e in [0,1], one per context e (an edge left-window -> right-window); x_e = 1 means charged.
# In a forward scheme, along e the kept position changes by -1 if e is uncharged and by 0..w-1 if charged.
# Walk through the window graph using edges in either direction: a forward steps (set F), backward steps
# split into B1 and B2. Position change is 0 around a closed walk and >= -(w-1) along any walk, which gives
#   x(F) - x(B2) >= ceil((a - |B1|) / w) - |B2|              (closed walks)
#   x(F) - x(B2) >= ceil((a - |B1| + 1) / w) - 1 - |B2|      (all walks)
# With no backward steps these are the closed-walk bound and the hitting-set condition.
# Usage: zig.py s w k maxlen SECONDS [directed]
import sys, time, math
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
INF = 1e18
def run(s, w, k, T, tl, directed=False, verbose=True):
    n = w+k; NC = s**n; NW = NC//s
    E = np.arange(NC); Lw = E//s; Rw = E % NW
    off = T+1; C = 2*T+3
    cs = np.arange(C) - off
    rc = np.where(cs > 0, -(-cs//w), 0).astype(float)          # ceil(c/w), 0 if c<=0 (trivial otherwise)
    ro = np.where(cs+1 > 0, -(-(cs+1)//w) - 1, -1).astype(float)
    rows=[]; rhs=[]; seen=set(); x=np.zeros(NC); val=0.0; t0=time.time(); rnd=0
    def dp(src):
        V=[np.full((NW,C),INF)]; V[0][src,off]=0.0
        for t in range(T):
            P=V[-1]; N=np.full((NW,C),INF)
            np.minimum.at(N[:,1:], Rw, P[Lw,:-1] + x[:,None])              # forward: c+1, cost x
            if not directed:
                np.minimum.at(N[:,:-1], Lw, P[Rw,1:])                      # backward B1: c-1, cost 0
                np.minimum.at(N, Lw, P[Rw] + (1-x)[:,None])                # backward B2: cost 1-x
            V.append(N)
        return V
    def back(V, t, v, ci):
        coef = {}; 
        while t>0:
            target=V[t][v,ci]; P=V[t-1]; done=False
            for e in np.nonzero(Rw==v)[0]:
                if ci>=1 and abs(P[Lw[e],ci-1]+x[e]-target)<1e-9: coef[e]=coef.get(e,0)+1; v=Lw[e]; ci-=1; done=True; break
            if not done and not directed:
                for e in np.nonzero(Lw==v)[0]:
                    if ci+1<C and abs(P[Rw[e],ci+1]-target)<1e-9: v=Rw[e]; ci+=1; done=True; break
                    if abs(P[Rw[e],ci]+(1-x[e])-target)<1e-9: coef[e]=coef.get(e,0)-1; v=Rw[e]; done=True; break
            assert done
            t-=1
        return coef
    while True:
        rnd+=1; cand=[]
        for src in range(NW):
            V=dp(src)
            S=np.stack(V[1:])                                  # (T, NW, C)
            vc = rc[None,:] - S[:,src,:]                       # closed
            i=np.unravel_index(np.argmax(vc), vc.shape)
            if vc[i]>1e-7: cand.append((vc[i],src,i[0]+1,src,i[1],True))
            vo = ro[None,None,:] - S
            j=np.unravel_index(np.argmax(vo), vo.shape)
            if vo[j]>1e-7: cand.append((vo[j],src,j[0]+1,j[1],j[2],False))
        if not cand: status="converged"; break
        cand.sort(key=lambda z:-z[0]); added=0
        for viol,src,t,v,ci,closed in cand[:300]:
            # recompute this source's layers to trace the walk
            V=dp(src); coef=back(V,t,v,ci)
            nb2=-sum(c for c in coef.values() if c<0)
            # rhs: cost = x(F) + |B2| - x(B2)  >= r   ->  x(F) - x(B2) >= r - |B2|   (|B2| counted with multiplicity along the walk)
            r=(rc if closed else ro)[ci]
            # multiplicity of B2 steps = number of -1 steps; recover from cost identity instead:
            cost=V[t][v,ci]; lin=sum(c*x[e] for e,c in coef.items()); b2=round(cost-lin)
            key=(tuple(sorted(coef.items())), r-b2)
            if key in seen: continue
            seen.add(key); rows.append(coef); rhs.append(r-b2); added+=1
        if not added: status="stalled"; break
        ri=[];ci_=[];d=[]
        for i,co in enumerate(rows):
            for e,c in co.items(): ri.append(i); ci_.append(e); d.append(float(c))
        A=csr_matrix((d,(ri,ci_)),shape=(len(rows),NC))
        res=linprog(np.ones(NC),A_ub=-A,b_ub=-np.array(rhs),bounds=(0,1),method="highs")
        x=res.x; val=res.fun
        if verbose: print(f"  round {rnd}: {len(rows)} cuts, value {val:.4f}, worst violation {cand[0][0]:.3f} [{time.time()-t0:.0f}s]",flush=True)
        if time.time()-t0>tl: status="time limit"; break
    return val,status,rows,rhs,x
if __name__=="__main__":
    s,w,k,T,tl=map(int,sys.argv[1:6]); directed=len(sys.argv)>6
    val,status,rows,rhs,x=run(s,w,k,T,tl,directed)
    nz=sum(1 for co in rows if any(c<0 for c in co.values()))
    print(f"{s} {w} {k} | {'directed only' if directed else 'zigzag'} walks len<={T} | LP value {val:.4f} -> {math.ceil(val-1e-6)} | {status}, {len(rows)} cuts ({nz} with backward steps)")
