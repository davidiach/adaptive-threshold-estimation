"""Rational algebra checks for the third stopped-walk score. No dependencies."""
from fractions import Fraction as Q
from math import comb, factorial


def require(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def polynomial(n, s):
    x, t = Q(1, n), Q(s*s, n)
    return 3 + 12*t - t*t + x*(2 - (2 + Q(1, n+1))*t)


def coefficients(x):
    return (56 - 7*x - 4*(1-x)/(1+x),
            (3 + 52*x + 42*x*x)/(1+x)**2,
            (2+x)/(1+x)**2)


def odd(n, s):
    return Q(s**3, n+1)


def even(n, s):
    return Q(s**6 - 8*s**4, (n+1)**2) + Q(10*s*s - 14*s**4, n+1)


def check_identities():
    """Clear denominators by n^4(n+1)^2. Each side then has degree <= 8
    in each of n and s. Equality on a 9 by 9 grid proves every identity,
    including at ties and endpoints. The grid need not be reachable.
    """
    for n in range(1, 10):
        for s in range(-4, 5):
            def delta(h):
                before = ((n+s)**2*h(n-1, s-1) + (n-s)**2*h(n-1, s+1))
                return h(n, s) - before*Q(1, 2*n*n)

            x, t = Q(1, n), Q(s*s, n)
            p = polynomial(n, s)
            a, b, c = coefficients(x)
            require(s*p == s*(6+7*t) + n*delta(odd), "mean", n, s)
            rhs = (9 + 156*t + 25*t*t + x*(16 - 13*t)
                   + x*x*(11 - a*t + b*t*t - c*t**3))
            require(p*p + delta(even) == rhs, "second moment", n, s)
            require(delta(lambda j, u: u*u) == -1 + (4-x)*t - t*t,
                    "quadratic", n, s)
            require(delta(lambda j, u: Q(u*u, j+1))
                    == -x + (4*x - x*x - Q(1, n+1))*t - x*t*t,
                    "weighted quadratic", n, s)
    print("Four bivariate identities certified over the rationals.")


def check_bounds():
    a, b, c = coefficients(Q(1))
    require(-a+b-c == -Q(51, 2), "n = 1")
    require(coefficients(Q(1, 2))[1] < 18 and 2*18 < 49, "n = 2")
    _, b, c = coefficients(Q(1, 3))
    require(b == Q(225, 16) and c == Q(21, 16) and b*b < 4*49*c, "n >= 3")
    require(sum(Q(7, 5)**k/factorial(k) for k in range(7)) > 4, "log 4")
    require(-9 + 16*Q(7, 5) - 13 + 11 - Q(51, 4) < 0, "remainder")
    require(Q(9+156+25*3, 1600) == Q(3, 20), "coefficient")
    print("Endpoint bounds, remainder and 3/20 coefficient checked.")


def check_short_tapes():
    """Independent forward propagation, including all partial survivors."""
    for p in (Q(0), Q(1, 7), Q(49, 100), Q(1, 2), Q(2, 3), Q(1)):
        alive = {0: Q(1)}
        control = Q(0)
        stopped = Q(0)
        moment = Q(0)
        expanded = Q(0)
        for n in range(1, 33):
            nxt = {}
            for s in range(-n, n+1, 2):
                reached = p*alive.get(s-1, 0) + (1-p)*alive.get(s+1, 0)
                hit = reached*Q(s*s, n*n+s*s)
                k = (n+s)//2
                w = Q(comb(n, k)**2, 2**n)*p**k*(1-p)**(n-k)
                nxt[s] = reached - hit
                require(nxt[s] == w, "survival", n, s, p)
                if s:
                    z = Q(n, 40*s)*polynomial(n, s)
                    control += hit*(40*z - Q(6*n, s) - 7*s)
                    stopped += hit
                    moment += hit*z*z
                else:
                    # Add ties only on the polynomial side of the identity.
                    expanded -= w*polynomial(n, 0)**2
                x, t = Q(1, n), Q(s*s, n)
                a, b, c = coefficients(x)
                expanded += w*(9 + 156*t + 25*t*t + x*(16-13*t)
                               + x*x*(11-a*t+b*t*t-c*t**3))
            alive = nxt
            require(stopped + sum(alive.values()) == 1, "mass", n, p)
            require(control == sum(w*odd(n, s) for s, w in alive.items()),
                    "finite mean correction", n, p)
            require(expanded - 1600*moment == sum(w*even(n, s) for s, w in alive.items()),
                    "finite second moment", n, p)
    print("Six laws through 32 flips, including the exact boundary terms.")


if __name__ == "__main__":
    check_identities()
    check_bounds()
    check_short_tapes()
