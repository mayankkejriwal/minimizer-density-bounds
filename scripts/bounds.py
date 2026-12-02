# Lower bounds of Kille et al. for forward schemes, as exact fractions.
from fractions import Fraction as F
def mobius(n):
    r=1; p=2
    while p*p<=n:
        if n%p==0:
            n//=p
            if n%p==0: return 0
            r=-r
        p+=1
    if n>1: r=-r
    return r
def M(s,n): return sum(mobius(n//p)*s**p for p in range(1,n+1) if n%p==0)//n   # aperiodic necklaces
def ceil(a,b): return -(-a//b)
def simple(w,k): return F(ceil(w+k,w), w+k)
def g(s,w,k): return F(sum(M(s,p)*ceil(p,w) for p in range(1,w+k+1) if (w+k)%p==0), s**(w+k))
def gprime(s,w,k):
    k2=k
    while k2%w!=1%w: k2+=1
    return max(g(s,w,k), g(s,w,k2))
