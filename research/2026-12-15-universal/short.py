"""Universal common-rule certificate on m=4 and 6 through 15 flips.

Every calculation uses integers. See the accompanying note for the
sign reduction and the Bernstein coefficient test.
"""
from itertools import combinations_with_replacement
from math import comb, gcd, isqrt

S = 100000
C = 50051
D = 10**8
PAY = {
    4: ((5600, 0), (0,)),
    6: ((12170, 0, 0), (2420, 0)),
    7: ((15500, 1000, 0, 0), (4000, 0, 0)),
    8: ((20000, 2200, 200, 0), (5500, 400, 0)),
    9: ((25000, 5000, 1000, 0, 0), (8000, 1000, 0, 0)),
    10: ((30000, 9000, 1000, 0, 0), (11000, 2000, 0, 0)),
    11: ((28800, 15600, 2800, 400, 0, 0), (15600, 2800, 400, 0, 0)),
    12: ((27750, 21700, 5050, 800, 100, 0), (21700, 5050, 800, 100, 0)),
    13: ((26500, 27500, 8500, 1500, 500, 0, 0), (27500, 8500, 1500, 500, 0, 0)),
    14: ((25500, 32000, 13000, 3000, 500, 0, 0), (32000, 13000, 3000, 500, 0, 0)),
    15: ((25000, 28700, 20200, 5500, 1100, 200, 0, 0),
         (28700, 20200, 5500, 1100, 200, 0, 0)),
}


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def mul(p, q):
    out = [0] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def powers(p, m):
    out = [[1]]
    for _ in range(m):
        out.append(mul(out[-1], p))
    return out


def rows(m, c, lo, hi):
    """Homogenized coefficients on x = (lo + hi*t)/(D*(1+t))."""
    check(0 <= lo < hi <= D and (hi <= c or lo >= c))
    P = powers([D+lo, D+hi], m)
    Q = powers([D-lo, D-hi], m)
    U = powers([2*D, 2*D], m)

    def pay(n, payments, prefix=0):
        # If prefix > 0, the first prefix outcomes must be identical.
        # Binomial counts include the possibilities of either common sign.
        f, h = [0]*(n+1), [0]*(n+1)
        check(len(payments) == (n+1)//2)
        for k, z in enumerate(payments):
            count = comb(n, k)
            if prefix:
                count = comb(n-prefix, k)
                if k >= prefix:
                    count += comb(n-prefix, k-prefix)
            plus, minus = mul(P[n-k], Q[k]), mul(P[k], Q[n-k])
            for i, (a, b) in enumerate(zip(plus, minus)):
                f[i] += count*z*(a-b)
                h[i] += count*z*z*(a+b)
        return mul(f, U[m-n]), mul(h, U[m-n])

    F, H = pay(m, PAY[m][0], 3 if m == 6 else 2)
    G, J = pay(m-2, PAY[m][1])
    if m == 6:
        # A first discrepancy at flip three has probability R/2.
        G3, J3 = pay(3, (1240, 0))
        check(all(value % 2 == 0 for value in G3 + J3))
        G = [g + h//2 for g,h in zip(G,G3)]
        J = [g + h//2 for g,h in zip(J,J3)]
    # R = 2 p (1-p). W is the numerator for the rounded-down weight.
    R = [2*v for v in mul(mul(P[1], Q[1]), U[m-2])]
    common = [D,D] if hi <= c else [lo,hi]
    W = mul(U[m], [D,D] if hi <= c else [c,c])
    factors = [mul(f, common) for f in (U[m], R, F, H, G, J)]
    for row in zip(*factors, W, strict=True):
        check(row[0] > 0)
        divisor = gcd(*row)
        yield tuple(v//divisor for v in row)


def nonnegative(d, b, a):
    """d + b*u + a*u^2 >= 0 for 0 <= u <= 1."""
    return d >= 0 and d+b+a >= 0 and (not -2*a < b < 0 or 4*a*d >= b*b)


def certify(m, parts):
    c = isqrt(4*D*D//(m+1))
    points = [x+(y-x)*j//parts for x,y in ((0,c),(c,D)) for j in range(parts)] + [D]
    table = [entry for lo,hi in zip(points,points[1:]) for entry in rows(m,c,lo,hi)]
    A = max(-(-v[2]//v[0]) for v in table)
    B = max(-(-v[4]//v[0]) for v in table)
    check(S % 2 == 0 and A >= 0 and B >= 0)
    # Twice the pointwise slack, multiplied by S^2 and the two
    # positive row denominators. Each row pair gives one quadratic.
    for (u,r,f,h,g,j,w), (v,t,k,l,p,q,y) in combinations_with_replacement(table, 2):
        cap = 2*A*u*v+B*(r*v+t*u)
        d = 2*C*C*w*y-h*v-l*u-r*q-t*j
        b = S*(f*v+k*u+r*p+t*g-cap)
        a = S*(cap-(S//2)*u*v)
        check(nonnegative(d, b, a), m, d, b, a)
    return len(table)*(len(table)+1)//2


if __name__ == '__main__':
    for m in [4, *range(6,16)]:
        count = certify(m, 8)
        print(f"m={m:2d} passed {count:5d} quadratic tests at {C}/{S}.")
