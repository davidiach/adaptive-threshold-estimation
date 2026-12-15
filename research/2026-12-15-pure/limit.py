"""Integer bounds for the pure-sign Gaussian saddle. Run with Python 3."""
from fractions import Fraction as F
from functools import lru_cache

N = 1500
S = 10**80
A = (F("2.828555330"), F("2.828555333"))
WIDE = (F("0.0002523059"), F("0.0002523066"))
NARROW = (F("0.0002523062566111"), F("0.0002523062544579"))
EPS = F(1, 10**15)
WEIGHTS = (41, 216, 27, 272, 27, 216, 41)


def check(test):
    if not test:
        raise ArithmeticError("Unverified bound")


def exp_interval(x):
    def lower(y):
        v = (1 + y / 2**120) * S
        n = v.numerator // v.denominator
        check(n > 0)
        for _ in range(120):
            n = n*n//S
        return n
    return lower(x), -(-S*S // lower(-x))


def mul(x, y):
    return x[0]*y[0]//S, -(-x[1]*y[1]//S)


def panel_weights():
    check(20*N % 6 == 0)
    for k in range(8):
        check(sum(w*i**k for i, w in enumerate(WEIGHTS))*(k+1)
              == 140*6**(k+1))
    return [82 if 0 < i < 20*N and i % 6 == 0 else WEIGHTS[i % 6]
            for i in range(20*N+1)]


def gauss():
    x = exp_interval(F(-50))
    ratio = exp_interval(F(10, N) - F(1, 2*N*N))
    change = exp_interval(F(-1, N*N))
    for w in panel_weights():
        yield w*x[0], w*x[1]
        x = mul(x, ratio)
        ratio = mul(ratio, change)


def curve(a, u):
    x = exp_interval(a*(u-10))
    ratio = exp_interval(a/N)
    for _ in range(20*N+1):
        yield x
        x = mul(x, ratio)


def error():
    # Degree 7 exactness, radius 1/3, panel half-width 3/N.
    rho = F(9, N)
    check(exp_interval(F(1, 18))[1] < 2*S)
    check(exp_interval(F(-50))[1]*10**21 < 1000*S)
    return 40*1100*rho**8/(1-rho) + F(1, 10**16)


def enclosure(lo, hi, scale=1):
    return (F(lo, 140*N*S*scale)-ERR, F(hi, 140*N*S*scale)+ERR)


def summary(a, c, u):
    # g(y) = 2(t+c)/(ct^2+2t+c) decreases with t = exp(ay).
    p, q = c.numerator, c.denominator

    def g2(t, up):
        num = 4*S**3*(q*t+p*S)**2
        den = (p*t*t+2*q*S*t+p*S*S)**2
        return -(-num//den) if up else num//den

    h, k = a.numerator, a.denominator
    lo = hi = dlo = dhi = 0
    for i, ((wl, wh), (tl, th)) in enumerate(zip(GAUSS, curve(a, u))):
        l = wl*g2(th, False)
        r = wh*g2(tl, True)
        lo += l
        hi += r
        z = 2*k*N+h*(i-10*N)
        dlo += min(z*l, z*r)
        dhi += max(z*l, z*r)
    l, r = enclosure(lo, hi, S)
    dl, dr = enclosure(dlo, dhi, S*k*N)
    return (l/UNIT[1], r/UNIT[0]), (dl, dr)


@lru_cache(maxsize=None)
def evaluate(a, c):
    r0, _ = summary(a, c, 0)
    ra, dg = summary(a, c, a)
    return (r0[0]-a*a*ra[1]/4, r0[1]-a*a*ra[0]/4), dg, r0


def verify():
    check(UNIT[0] > 2 and UNIT[1] < 3)
    check(A[0]**2 > 7 and A[1] < 3)
    check(F("0.0002") < WIDE[0] < WIDE[1] < F("0.001"))
    width = A[1]-A[0]
    check(evaluate(A[0], WIDE[0])[0][1] < -73*width)
    check(evaluate(A[0], WIDE[1])[0][0] > 73*width)
    for i, (a, c) in enumerate(zip(A, NARROW)):
        check(WIDE[0] < c-EPS < c+EPS < WIDE[1])
        check(evaluate(a, c-EPS)[0][1] < 0)
        check(evaluate(a, c+EPS)[0][0] > 0)
        # G is unnormalized here. UNIT < 3.
        lo, hi = evaluate(a, c)[1]
        check(lo > 300000*EPS if i == 0 else hi < -300000*EPS)
    low = evaluate(A[0], WIDE[0])[2][0]
    high = evaluate(A[1], WIDE[1])[2][1]
    check(4*F("0.500395465")**2 < low)
    check(high < 4*F("0.500395467")**2)
    print("0.500395465 < pure-sign limit < 0.500395467")


if __name__ == "__main__":
    ERR = error()
    GAUSS = list(gauss())
    UNIT = enclosure(sum(x for x, _ in GAUSS), sum(y for _, y in GAUSS))
    verify()
