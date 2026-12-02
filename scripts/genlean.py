# Generate the Lean certificate files in lean/MinimizerDensity/: exact minimum densities and lower bounds for small parameter
# sets, each proved by (a) a closed-walk packing (lower bound) and (b) an explicit forward scheme.
import sys, math
import numpy as np
from fractions import Fraction as F
from functools import reduce
from scipy.sparse import lil_matrix
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from certify import build, exact_value
def scheme_table(s, w, k, target, tlimit=400):
    n = w+k; NW = s**(n-1); NC = s**n; nv = NW*w + NC
    cons=[]; lo=[]; hi=[]
    def add(d,l,h): cons.append(d); lo.append(l); hi.append(h)
    for W in range(NW): add({W*w+a:1 for a in range(w)},1,1)
    for c in range(NC):
        L=c//s; R=c%NW
        for a in range(w):
            for b in range(w):
                if a>b+1: add({L*w+a:1,R*w+b:1} if (L,a)!=(R,b) else {L*w+a:2}, -np.inf, 1)
                elif b+1!=a:
                    d={NW*w+c:-1}; d[L*w+a]=d.get(L*w+a,0)+1; d[R*w+b]=d.get(R*w+b,0)+1; add(d,-np.inf,1)
    M=lil_matrix((len(cons),nv))
    for i,d in enumerate(cons):
        for j,v in d.items(): M[i,j]=v
    cvec=np.zeros(nv); cvec[NW*w:]=1
    res=milp(cvec,constraints=LinearConstraint(M.tocsc(),lo,hi),integrality=np.ones(nv),bounds=Bounds(0,1),options={"time_limit":tlimit})
    if res.x is None: return None
    tab=[max(range(w), key=lambda a: res.x[W*w+a]) for W in range(NW)]
    # recount exactly
    ch=0
    for c in range(NC):
        L=c//s; R=c%NW
        assert tab[L] <= tab[R]+1
        if tab[R]+1 != tab[L]: ch+=1
    return tab if ch==target else None
def lean_list(c): return "[" + ", ".join(map(str,c)) + "]"
def emit(s, w, k, pmax, mode):
    n=w+k; m=k-1; NC, walks, A, obj = build(s,w,k,pmax)
    name=f"Example{s}{w}{k}"
    if mode=="disjoint":
        res=milp(-obj,constraints=LinearConstraint(A,-np.inf,np.ones(NC)),integrality=np.ones(len(walks)),bounds=Bounds(0,1),options={"time_limit":300})
        sel=[(walks[j][0],1) for j in range(len(walks)) if res.x[j]>0.5]; D=1
    else:
        res=linprog(-obj,A_ub=A,b_ub=np.ones(NC),bounds=(0,None),method="highs")
        supp=[j for j in range(len(walks)) if res.x[j]>1e-9]
        from walklp import simplex
        cols=[(len(walks[j][0]),walks[j][0],walks[j][1]) for j in supp]
        val0,ysol=simplex(NC,cols,[-(-len(walks[j][0])//w) for j in supp])
        y=[F(0)]*len(walks)
        for jj,v in ysol.items(): y[supp[jj]]=v
        val,mx=exact_value(NC,walks,y,w); assert mx<=1, mx
        assert abs(float(val)-(-res.fun))<1e-6, (val,res.fun)
        D=reduce(lambda a,b:a*b//math.gcd(a,b),[yy.denominator for yy in y if yy],1)
        sel=[(walks[j][0],int(y[j]*D)) for j in range(len(walks)) if y[j]]
    S=sum(a*(-(-len(c)//w)) for c,a in sel); B=-(-S//D)
    tab=scheme_table(s,w,k,B)
    N=len(sel)
    out=[f"namespace {name}\n\nopen Minimizer\n"]
    out.append(f"/-- {N} circular strings (found by linear programming outside Lean). -/")
    out.append(f"def walkList : Fin {N} → List (Fin {s}) :=\n  ![" + ",\n    ".join(lean_list(c) for c,a in sel) + "]\n")
    out.append(f"def walkLen (i : Fin {N}) : ℕ := (walkList i).length\n")
    out.append(f"def walkStr (i : Fin {N}) (n : ℕ) : Fin {s} := (walkList i).getD n 0\n")
    if D==1:
        out.append(f"/-- **Lower bound:** every scheme for (σ, w, k) = ({s}, {w}, {k}) has at least {B} charged\ncontexts (of {NC}). -/")
        out.append(f"theorem charged_ge (f : Scheme (Fin {s}) {w} {m}) : {B} ≤ chargedCount f := by\n"
                   f"  have h := walk_packing_bound (w := {w}) (m := {m}) (by norm_num) f walkLen walkStr\n"
                   f"    (by decide) (by decide +kernel)\n"
                   f"  have hsum : ∑ i : Fin {N}, (walkLen i + {w} - 1) / {w} = {S} := by decide +kernel\n  omega\n")
    else:
        out.append(f"/-- Weights of the circular strings, in units of 1/{D}. -/")
        out.append(f"def walkWt : Fin {N} → ℕ :=\n  ![" + ", ".join(str(a) for c,a in sel) + "]\n")
        out.append("set_option maxHeartbeats 0 in")
        out.append(f"/-- **Lower bound:** every scheme for (σ, w, k) = ({s}, {w}, {k}) has at least {B} charged\ncontexts (of {NC}). The weighted packing gives {S}/{D}, which rounds up to {B}. -/")
        out.append(f"theorem charged_ge (f : Scheme (Fin {s}) {w} {m}) : {B} ≤ chargedCount f := by\n"
                   f"  have h := walk_packing_bound_weighted (w := {w}) (m := {m}) (by norm_num) f walkLen walkStr\n"
                   f"    (by decide +kernel) walkWt {D} (by decide +kernel)\n"
                   f"  have hsum : ∑ i : Fin {N}, walkWt i * ((walkLen i + {w} - 1) / {w}) = {S} := by decide +kernel\n  omega\n")
    if tab:
        L=n-1
        idx=" + ".join((f"{s**(L-1-i)} * " if L-1-i>0 else "") + f"(W {i}).val" for i in range(L))
        out.append(f"/-- An optimal forward scheme (found by integer programming outside Lean): the position\nkept in each window, indexed by the window read as a number in base {s}. -/")
        out.append(f"def bestTable : List (Fin {w}) := {lean_list(tab)}\n")
        out.append(f"def bestScheme : Scheme (Fin {s}) {w} {m} := fun W =>\n  bestTable.getD ({idx}) 0\n")
        out.append("theorem bestScheme_forward : Forward bestScheme := by\n  unfold Forward\n  decide +kernel\n")
        out.append(f"theorem bestScheme_charged : chargedCount bestScheme = {B} := by\n  unfold chargedCount\n  decide +kernel\n")
        out.append(f"/-- **The minimum is exactly {B} of {NC}.** -/")
        out.append(f"theorem min_density :\n    (∀ f : Scheme (Fin {s}) {w} {m}, {B} ≤ chargedCount f) ∧\n"
                   f"      ∃ f : Scheme (Fin {s}) {w} {m}, Forward f ∧ chargedCount f = {B} :=\n"
                   f"  ⟨charged_ge, bestScheme, bestScheme_forward, bestScheme_charged⟩\n")
    out.append(f"end {name}\n")
    print(f"({s},{w},{k}): {N} walks, D={D}, sum={S}, bound={B}, scheme {'found' if tab else 'NOT found'}", file=sys.stderr)
    return "\n".join(out), name, bool(tab)
header='''/-
  Exact minimum densities of forward sampling schemes for small parameters.

  THIS FILE IS GENERATED (minimizer/genlean.py). The circular strings, their
  weights and the optimal schemes were found by linear and integer
  programming outside Lean. Lean checks everything from scratch, so nothing
  here depends on trusting those programs.

  Each section proves, for one (σ, w, k):
  * `charged_ge`: every scheme has at least B charged contexts, by the
    closed-walk packing bound of `MinimizerWalks.lean`;
  * `min_density` (when present): a forward scheme with exactly B charged
    contexts exists, so the minimum density is exactly B / σ^(w+k).

  In each case the best published general lower bound (Kille et al., g′) is
  strictly smaller than B.
-/
import MinimizerDensity.Walks

open Finset

'''
if __name__=="__main__":
    # Usage: genlean.py OUTDIR
    # Writes OUTDIR/Examples.lean (three exact minima) and OUTDIR/Example<swk>.lean (four lower bounds).
    # The certificates depend on which optimal LP solution the solver returns, so regenerated files can
    # differ from the ones in the repository while proving the same statements.
    import os
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    parts=[]; names=[]
    for (s_,w,k,pmax,mode) in [(2,4,2,12,"disjoint"),(2,5,2,12,"disjoint"),(2,4,3,12,"weighted")]:
        txt,name,has=emit(s_,w,k,pmax,mode); parts.append(txt); names.append((name,has))
    footer="\n".join(f"#print axioms {n}.{'min_density' if has else 'charged_ge'}" for n,has in names)+"\n"
    open(os.path.join(out,"Examples.lean"),"w").write(header+"\n".join(parts)+"\n"+footer)
    for (s_,w,k,pmax,mode) in [(2,6,2,14,"disjoint"),(2,3,5,14,"weighted"),(3,2,2,9,"weighted"),(4,2,2,8,"weighted")]:
        txt,name,has=emit(s_,w,k,pmax,mode)
        footer=f"#print axioms {name}.{'min_density' if has else 'charged_ge'}\n"
        open(os.path.join(out,f"{name}.lean"),"w").write(header+txt+"\n"+footer)
