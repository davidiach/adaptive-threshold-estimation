"""Integer certificates for the two point-mass lower bounds in point-mass.md."""

from fractions import Fraction as F

U = F(2829, 1000)
BETA = F(1378, 100000)
DENOM = 1 + 4 * BETA / U**2
S = 10**30


def check(condition):
    if not condition:
        raise ArithmeticError("point-mass certificate failed")


def exp_floor(a, d):
    """Lower bound on S exp(a/d) by 40 squarings, rounded down."""
    y = S + (S * a) // (d << 40)
    check(y >= 0)
    for _ in range(40):
        y = y * y // S
    return y


def atan_sum(d, n):
    return sum(F((-1)**i, (2*i + 1) * d**(2*i + 1)) for i in range(n))


def gaussian_certificate():
    # Machin's identity, with alternating series upper and lower bounds.
    pi_upper = 16 * atan_sum(5, 9) - 4 * atan_sum(239, 4)
    phi0 = F(3989422804, 10**10)
    check(2 * pi_upper * phi0**2 < 1)

    # Composite midpoint rule on [0, 7] with mesh 1/n.
    n = 12000
    a, d = U.numerator, U.denominator
    b, e = BETA.numerator, BETA.denominator
    c = b * exp_floor(-a*a, 2*d*d) // e
    total = 0
    for i in range(7*n):
        j = 2*i + 1
        g = exp_floor(-j*j, 8*n*n)
        lp = exp_floor(a*j*d - a*a*n, 2*d*d*n)
        lm = exp_floor(-a*j*d - a*a*n, 2*d*d*n)
        v = b * (lp + lm) // (2*e)
        # q = (v + c^2)/(1 + v) is increasing in both arguments.
        total += g * (S*v + c*c) // (S * (S + v))
    integral = F(total, n*S) - F(7*5, 24*n*n)
    return (1 + 2 * phi0 * integral) / (4 * DENOM)


def finite_certificate():
    # B in [10000, 10001). L(k+1)/L(k) = (d+a)/(d-a).
    m = 10000
    drift = U / 100
    a, d = drift.numerator, drift.denominator
    scale = 10**200
    y = scale * BETA.numerator * (d-a)**m // (BETA.denominator * d**m)
    check(y > 0)
    weights = [scale + y]
    for _ in range(m):
        y = y * (d+a) // (d-a)
        weights.append(scale + y)
    total, coeff = 0, 1
    for k in range(m+1):
        p, q = weights[k], weights[m-k]
        total += coeff * (p*q // (2*(p+q)))
        coeff = coeff * (m-k) // (k+1)
    return F(total, scale << m) / DENOM


if __name__ == "__main__":
    check(finite_certificate() > F("0.5003952")**2)
    print("B in [10000, 10001): common RMS coefficient > 0.5003952")
    check(gaussian_certificate() > F("0.50039546")**2)
    print("liminf of common RMS coefficient > 0.50039546")
