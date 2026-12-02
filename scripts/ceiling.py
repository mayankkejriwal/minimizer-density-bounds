# Ceiling on the closed-walk bound, from a feasible price assignment (LP duality).
# Price every context c = max over p >= n of ceil(p/w)/p; a context whose smallest period is p < n
# gets price max over its periods d<n of ceil(d/w)/d if that is larger. Every closed walk W then has
# price(W) >= ceil(|W|/w), so NO packing of closed walks can exceed the total price.
from fractions import Fraction as F
from bounds import gprime, M
import sys
def ceilq(p,w): return -(-p//w)
def ceiling(s,w,k):
    n=w+k
    c=max(F(ceilq(p,w),p) for p in range(n,n+3*w+2))
    tot=c*s**n
    # contexts by smallest period m<n : count = number of length-n strings with smallest period m
    # a string with periods d1,d2 (d1+d2<=n) has period gcd; we just take, per string, the best price over all its periods.
    # exact count needs care for d > n/2; do it by brute force for small n, estimate otherwise.
    return c, tot
def brute(s,w,k):
    import itertools
    n=w+k; c=max(F(ceilq(p,w),p) for p in range(n,n+3*w+2)); tot=F(0)
    for x in itertools.product(range(s),repeat=n):
        pr=c
        for d in range(1,n):
            if all(x[i]==x[i+d] for i in range(n-d)): pr=max(pr,F(ceilq(d,w),d))
        tot+=pr
    return c,tot
def estimate(s,w,k):
    n=w+k; c=max(F(ceilq(p,w),p) for p in range(n,n+3*w+2))
    extra=sum(F(s)**(d-n)*max(F(0),F(ceilq(d,w),d)-c) for d in range(1,n))   # union bound over periods
    return c, float(extra/c)
if __name__ == "__main__":
    lp={(2,3,2):15,(2,4,2):24,(2,4,3):44.33,(2,5,2):38.82,(3,2,2):50,(3,3,2):108,(3,4,2):254.75,(4,2,2):156,(4,3,2):446.63,(4,4,2):1409.81,(4,5,2):4728.5,(4,3,3):1757.71,(4,4,3):5470.0,(4,2,4):2343.96}
    print("s w k | g' | closed-walk LP | ceiling | ceiling gain over g'")
    for (s,w,k),v in lp.items():
        c,tot=brute(s,w,k); gp=float(gprime(s,w,k)*s**(w+k))
        print(f"{s} {w} {k} | {gp:.2f} | {v} | {float(tot):.2f} | {100*(float(tot)-gp)/gp:+.2f}%  {'VIOLATION' if v>float(tot)+0.01 else ''}")
    print("realistic sizes: max relative gain of any closed-walk packing over the uniform price c (union bound)")
    for (s,w,k) in [(4,5,3),(4,8,4),(4,10,5),(4,12,8),(4,19,7),(4,24,9),(4,10,15),(4,11,21),(4,19,31),(20,5,3),(20,10,5)]:
        c,e=estimate(s,w,k); print(f"{s} {w} {k} | uniform price {float(c):.5f} = {float(c)*w:.3f}/w | at most +{100*e:.2f}%")
