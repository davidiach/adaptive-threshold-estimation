"""Finite bridge for the uniform point-mass obstruction. See uniform-point.md."""

from fractions import Fraction as F
from math import comb, isqrt

TARGET = F("0.50022328")
CUT = 20_000
S = 10**30


def bridge():
    """Compare the quantitative normal approximation with the target."""
    u = F("2.829")
    b = F("0.01378")
    d = 1 + 4*b/u**2
    if u**4 >= 65:
        raise ValueError("Invalid derivative bound")
    q = 4*F("0.50039546")**2*d - 1
    lower = (q - F(65, 6*CUT)) * (1-F(34, CUT-9))
    if (1+lower)/(4*d) <= TARGET**2:
        raise ValueError("Insufficient normal approximation")


def window(lo, hi, x, b):
    """Lower bound with hi flips and the denominator at budget lo."""
    a, d = x.numerator, x.denominator
    if not (0 < x <= 1 and lo*x*x > 4 and b > 0):
        raise ValueError("Invalid parameters")
    n, r = hi//2, hi % 2
    # Binomial mass at k=n; when hi is odd its reflection is distinct.
    mass = S * comb(hi, n) // (1 << hi)
    def term(k):
        return S * b.numerator * (d+a)**k * (d-a)**(hi-k) // (b.denominator * d**hi)
    if a == d:
        # The alternative can only produce a unanimous tape.
        p = F(2, 2**hi)
        return ((1-p)/4 + p*(1+b*2**hi)/(2*(2+b*2**hi))) / (1 + 4*b/(lo*x*x))
    lp, lm = term(n), term(n+r)
    total = 0
    for k in range(n, -1, -1):
        if not mass:
            break
        A, D = S + lp, S + lm
        total += (1 if 2*k == hi else 2) * mass * (A*D // (2*(A+D)))
        mass = mass * k // (hi-k+1)
        lp = lp * (d-a) // (d+a)
        lm = lm * (d+a) // (d-a)
    return F(total, S*S) / (1 + 4*b/(lo*x*x))


def cases():
    small = [(1000, 700), (958, 599), (892, 604), (842, 640), (804, 694)]
    for m, (x, b) in enumerate(small, 6):
        yield m, m, F(x, 1000), F(b, 100000)
    lo = 11
    while lo < CUT:
        hi = min(CUT-1, lo + lo//24)
        u = F(2829, 1000) - F(3, hi)
        x = F(isqrt((10**12 * u*u)//hi), 10**6)
        b = F(1378, 100000) - F(75, 1000*hi)
        yield lo, hi, x, b
        lo = hi+1


if __name__ == "__main__":
    from point_mass import gaussian_certificate
    if gaussian_certificate() <= F("0.50039546")**2:
        raise ValueError("Gaussian certificate failed")
    bridge()
    if window(5, 5, F(1), F(1, 136)) <= F("0.5001731")**2:
        raise ValueError("Five flips failed")
    print("B in [5, 6): common RMS coefficient > 0.5001731")
    next_lo, count = 6, 0
    for lo, hi, x, b in cases():
        if lo != next_lo or hi < lo or window(lo, hi, x, b) <= TARGET**2:
            raise ValueError((lo, hi))
        next_lo, count = hi+1, count+1
    if next_lo != CUT:
        raise ValueError("Incomplete coverage")
    print("B >= 6: common RMS coefficient >", TARGET)
    print(count, "finite windows and the quantitative bound from", CUT)
