"""A single round cannot attain the five-flip bound, even for local drifts."""

from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, isqrt
from pathlib import Path

P = Q(11, 500)
BETA = P/(1-P)
C = Q("0.50065")
CUT = 20_000
S = 10**30


def point_module():
    path = Path(__file__).resolve().parents[1] / "2026-12-15-universal" / "point_mass.py"
    spec = spec_from_file_location("point_mass", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    if module.S != S:
        raise ValueError("inconsistent scales")
    return module


def divergence(j, x):
    """Upper bound on 1 - residual. Start at the central binomial term."""
    a, d = x.numerator, x.denominator
    n = j//2
    mass = S*comb(j, n)//(1 << j)

    def term(k):
        return S*BETA.numerator*(d+a)**k*(d-a)**(j-k)//(BETA.denominator*d**j)

    lp, lm = term(n), term(j-n)
    total = 0
    for k in range(n, -1, -1):
        if not mass:
            break
        left, right = S+lp, S+lm
        residual = 2*left*right//(left+right)
        total += (1 if 2*k == j else 2)*mass*residual
        mass = mass*k//(j-k+1)
        lp = lp*(d-a)//(d+a)
        lm = lm*(d+a)//(d-a)
    return 1-(1-P)*Q(total, S*S)


def interval(lo, hi):
    """Certify a common strong drift for lo through hi, or request a shorter block."""
    x = Q(isqrt(9*10**8//hi), 10000)
    if not (4 < lo*x*x <= hi*x*x <= 9 and x < 1):
        raise ArithmeticError("drift outside range")
    w = 1-P+2*P/(x*Q(isqrt(lo*10**10), 10**5))
    rate = 1-4*(C*w)**2
    if rate <= Q(1, 100):
        return False
    start = lo//4+1
    while start <= hi:
        step = 5 if 4*start < 3*lo else 2
        end = min(hi, start + start*step//100)
        if divergence(end, x)*hi >= rate*start:
            return False
        start = end+1
    return True


def normal(u, exp_floor):
    """Lower bound on the Gaussian expectation of the logistic expression."""
    n = 180
    a, d = u.numerator, u.denominator
    b, e = BETA.numerator, BETA.denominator
    c = b*exp_floor(-a*a, 2*d*d)//e
    total = 0
    for i in range(7*n):
        j = 2*i+1
        g = exp_floor(-j*j, 8*n*n)
        lp = exp_floor(a*j*d-a*a*n, 2*d*d*n)
        lm = exp_floor(-a*j*d-a*a*n, 2*d*d*n)
        v = b*(lp+lm)//(2*e)
        total += g*(S*v+c*c)//(S*(S+v))
    return 2*Q(39894228, 10**8)*(Q(total, n*S)-Q(7*5, 24*n*n))


def large():
    point = point_module()
    pi_upper = 16*point.atan_sum(5, 9)-4*point.atan_sum(239, 4)
    if 2*pi_upper*Q(39894228, 10**8)**2 >= 1:
        raise ArithmeticError("Gaussian factor")
    rate = 1-4*(C*(1-P/3))**2
    if rate <= Q(1, 100):
        raise ArithmeticError("short block")
    for i in range(60, 120):
        u = Q(i+1, 40)
        r = Q(i*i, 120**2)
        j = CUT*r
        low = (normal(u, point.exp_floor)-u**4/(6*j))*(1-u**4/(2*(j-u*u)))
        if not (low > 0 and 1-(1-P)*(1+low) < rate*r):
            raise ArithmeticError(("large block", i))


def verify():
    # Bound exp(9/4) from above with exp(x) <= 1/(1-x) for 0 <= x < 1.
    if P**2/(2*(1-P))*4*(1-Q(9, 4*256))**(-256) >= Q(1, 100):
        raise ArithmeticError("short block divergence")
    if (C**2-Q("0.50064")**2)*(1-P)**2 <= Q(5, 10**8):
        raise ArithmeticError("coupling slack")
    lo, count = 39, 0
    while lo < CUT:
        for gap in (lo//40, lo//80, 0):
            hi = min(lo+gap, CUT-1)
            if interval(lo, hi):
                break
        else:
            raise ArithmeticError(("uncovered budget", lo))
        lo = hi+1
        count += 1
    large()
    print(count, "finite intervals and 60 Gaussian comparisons passed.")


if __name__ == "__main__":
    verify()
