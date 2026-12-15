"""Exact polynomial certificate for pages 4–5 of balance.pdf. Standard library only."""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import zip_longest

BOUND = Q(507, 1000)
L = Q(37, 80)
V = Q(5, 12)
M = 48
J = 17


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


# Polynomials are lists in increasing degree. Keep all arithmetic rational.
def add(*polys):
    return [sum(col) for col in zip_longest(*polys, fillvalue=0)]


def scale(p, factor):
    return [factor * value for value in p]


def mul(*polys):
    out = [1]
    for p in polys:
        result = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            if a:
                for j, b in enumerate(p):
                    if b:
                        result[i+j] += a*b
        out = result
    return out


def square(p):
    return mul(p, p)


def even(p):
    return [v for a in p for v in (a, 0)][:-1]


def transform(p, a, b):
    """Coefficients of (1+x)^n p((a+b*x)/(1+x)), n = len(p)-1."""
    out = [p[-1]]
    factor = [1]
    for c in reversed(p[:-1]):
        factor = add(factor, [0] + factor)
        out = add(mul(out, [a, b]), scale(factor, c))
    return out


def positive(p, a, b, depth=10):
    if min(transform(p, a, b)) >= 0:
        return
    check(depth > 0, "subdivision limit", a, b)
    mid = (a+b)*Q(1, 2)
    positive(p, a, mid, depth-1)
    positive(p, mid, b, depth-1)


def ceiling(bias, noise, k, resolved=False):
    """BOUND^2 minus the pointwise squared ratio, given twice the bias
    and the noise term with the appropriate scale already applied.
    The resolved version uses x = d sqrt(N).
    """
    err = scale(square(bias), Q(1, 4))
    if resolved:
        err = [0, 0] + scale(err, k)
        return add([BOUND**2], scale(err, -1), scale(square(noise), -k/(k-2)))
    return add([BOUND**2], scale(err, -1), scale(square(noise), -1/(k-2)))


def finite():
    # Variable d, rather than d sqrt(N). Generate g and c directly from G.
    for n in range(4, M):
        g = [Q((-4)**j * comb(2*n-2*j, n-j) * comb(n-j, j), 4**n)
             for j in range(n//2+1)]
        c = [a * Q(2*(n-2*j), 2*j+1) for j, a in enumerate(g)]
        g, c = even(g), even(c)
        bias = [1] + scale(c, -1)
        noise = add(scale(c, L), scale(g, -V*n))
        for k in (Q(max(52, 15*n-9), n), Q(15*n+5, n)):
            err = add(scale(square(bias), Q(1, 4)),
                      scale(square(noise), 1/(n*(k-2))))
            for ratio in (err, [0, 0] + scale(err, n*k)):
                positive(add([BOUND**2], scale(ratio, -1)), 0, Q(1, 2))
    print(f"Both ratios for every cap from 4 through {M-1} passed")


def lower_series():
    # Coefficient of y^j in D(t) [C_J(t,y) - C_J(0,y)], t = 1/N.
    den = [[1, -Q(2*i+1, 2)] for i in range(J)]
    common = mul(*den)
    rows = []
    limit = []
    for j in range(J+1):
        a = Q((-1)**j, (2*j+1)*factorial(j))
        limit.append(a)
        num = mul(*([1, -i] for i in range(1, 2*j+1)), *den[j:])
        rows.append(scale(add(num, scale(common, -1)), a))
    # Homogenize t to one degree across rows, then certify each coefficient
    # as a polynomial of y. A nonnegative sum of nonnegative terms suffices.
    by_y = [transform(p + [0]*(2*J+1-len(p)), 0, Q(1, M)) for p in rows]
    for p in zip(*by_y):
        positive(list(p), 0, 4)
    print("Bivariate survival-sum comparison passed")
    return even(limit)


def large():
    lo, hi = Q(562, 1000), Q(565, 1000)
    w = Q(comb(2*M, M), 4**M)
    check(lo**2 < M*w*w and (M+Q(1, 3))*w*w < hi**2, "Wallis bounds")
    check(2*J+2 < M and J > 4 and J % 2, "series length")
    check((1-Q(1, M))*(1-Q(2, M))*(1-Q(3, M))/2 > Q(43, 100),
          "quadratic coefficient")
    a = [0] + scale(lower_series(), 2*lo)
    bias = add([1], scale(a, -1))
    short = Q(23, 20)
    g = even([1, -1, Q(43, 100), -Q(1, 6)])
    positive(g, 0, short)
    # Convexity at the lower endpoint uses L*A_low >= V*H_low.
    noise = add(scale(a, L), [0] + scale(g, -V*lo))
    positive(noise, 0, short)
    positive(a, 0, 2)
    positive(bias, 0, 2)
    for k in (15-Q(9, M), 15+Q(5, M)):
        limit = k*L**2/(k-2)
        check(limit < BOUND**2, "resolved limit")
        check(k*Q(4, 50) < 4*limit*(2-Q(1, 50)), "tail")
        check(k*Q(3, 10)**2 > 1, "unresolved endpoint")
        coarse = [2*hi*L-lo*V, 0, lo*V]
        positive(ceiling(bias, coarse, k), 0, Q(3, 10))
        positive(ceiling(bias, noise, k, True), 0, short)
        positive(ceiling(bias, scale(a, L), k, True), short, 2)
    check(sum(Q(4**i, factorial(i)) for i in range(9)) > 50, "exp(4)")
    print(f"Both ratios for all caps >= {M} passed")


def small():
    check(Q(1, 4)+Q(1, 169) < BOUND**2, "one-flip score")
    for n in range(4, 51):
        # b = sqrt(n)/13. A negative endpoint requires b(b-1/2) <= 1/16.
        check(Q(n, 169) <= Q(9, 25), "scale")
        check((n+1)*(Q(169, 1024*n)+Q(1, 676)) < BOUND**2, "small", n)
    print("One-flip regime passed")


if __name__ == "__main__":
    small()
    finite()
    large()
