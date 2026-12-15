"""Run alongside limit.py. Bounds for the large-budget correction."""
from fractions import Fraction as F
from limit import A, WIDE, N, S, check, curve, gauss, exp_interval

def score(t, c, up):
    p, q = c.numerator, c.denominator
    v = p*q*(t*t+S*S)
    n = S*(v+2*p*p*t*S)
    d = v+2*q*q*t*S
    return -(-n//d) if up else n//d


def verify():
    masses = list(gauss())
    lower = [score(t, WIDE[0], False) for t, _ in curve(A[0], 10)]
    upper = [score(t, WIDE[1], True) for _, t in curve(A[1], 10)]
    lo = hi = 0
    for i, (l, h) in enumerate(masses):
        j = abs(i - 10*N)
        w = j**4-6*j*j*N*N+3*N**4
        x, y = w*l*lower[j], w*h*upper[j]
        lo += min(x, y)
        hi += max(x, y)
    r = F(9, N)
    err = 40*100000*r**8/(1-r) + F(1, 10**14)
    unit_lo = F(sum(l for l, _ in masses), 140*N*S)-err
    unit_hi = F(sum(h for _, h in masses), 140*N*S)+err
    low = (F(lo, 140*N**5*S*S)-err)/unit_hi
    high = (F(hi, 140*N**5*S*S)+err)/unit_lo
    check(F(".11956") < low < high < F(".11958"))
    a, d = A
    h0 = 4*WIDE[0]*F(exp_interval(a*a/2)[0], S)/(d*d)
    h1 = 4*WIDE[1]*F(exp_interval(d*d/2)[1], S)/(a*a)
    c0, c1 = F(".500395465"), F(".500395467")
    for h in (h0, h1):
        for c in (c0, c1):
            slope = c*h/(2*(1+h))
            check(F(".001711") < slope < F(".001713"))
            for u in (a, d):
                for v in (low, high):
                    base = slope*(u**4-8*u*u)/12-v/(96*c*(1+h))
                    check(-F(".002472") < base < -F(".002470"))
    print("Correction intercept in (-0.002472,-0.002470)"
          " and slope in (0.001711,0.001713)")


if __name__ == "__main__":
    verify()
