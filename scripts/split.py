# Explicit "period split" packing. P = contexts with period l-1 (first = last symbol), served by the
# rotation cycles of length dividing l-1. Q = the rest, served by all circular strings s of length
# 2(l-1) with s(j) != s(j+l-1), each Q-context loaded exactly once with weight (sigma-1)^(2-l).
from fractions import Fraction as F
from math import gcd
from bounds import mobius, M, gprime
def ceilq(a,b): return -(-a//b)
def chrom_cycle(n, s):
    if n == 1: return 0
    if n == 2: return s*(s-1)
    return (s-1)**n + (-1)**n*(s-1)
def split_value(s, w, k):
    l = w+k; p = 2*(l-1)
    P = sum(M(s,d)*ceilq(d,w) for d in range(1,l) if (l-1)%d==0)
    def A(d):
        g = gcd(d, l-1); return chrom_cycle(d//g, s)**g
    Q = F(0)
    for d in range(1, p+1):
        if p % d: continue
        prim = sum(mobius(d//e)*A(e) for e in range(1,d+1) if d%e==0)   # primitive valid linear strings of length d
        assert prim % d == 0
        Q += (prim//d)*ceilq(d,w)
    return P + Q/F((s-1)**(l-2))
if __name__ == "__main__":
    wins = []
    for s in (2,3,4):
        for w in range(2,13):
            for k in range(2,40):
                v = split_value(s,w,k); gp = gprime(s,w,k)*s**(w+k)
                if v > gp: wins.append((s,w,k,float(v),float(gp), ceilq(v.numerator,v.denominator)-ceilq(gp.numerator,gp.denominator)))
    for x in wins: print(x)
    print(len(wins))
    for (s,w,k) in [(2,3,2),(2,4,2),(2,5,2),(2,6,2)]: print(s,w,k,split_value(s,w,k))
