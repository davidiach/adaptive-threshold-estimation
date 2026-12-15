"""Coefficient inequalities for the single-crossing argument. Python 3."""
from fractions import Fraction as F


# Keys (i,j) encode t^i c^j. The parameter A enters affinely.
def add(*terms):
    out = {}
    for factor, p in terms:
        for key, coeff in p.items():
            out[key] = out.get(key, 0) + factor*coeff
    return {k: v for k, v in out.items() if v}


def mul(p, q):
    out = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            key = i+k, j+l
            out[key] = out.get(key, 0) + a*b
    return {k: v for k, v in out.items() if v}


def dot(p):
    """Apply t d/dt."""
    return {(i, j): i*a for (i, j), a in p.items() if i}


def verify_lower(p, bounds):
    residual = add((1, p), (-1, bounds))
    for i in {i for i, _ in residual}:
        row = {j: v for (k, j), v in residual.items() if k == i}
        j0 = min(row)
        lower = row[j0] + sum(min(0, v)*F(1, 1000)**(j-j0)
                              for j, v in row.items() if j > j0)
        if lower < 0:
            raise ArithmeticError((i, j0, lower))


def verify():
    n = {(3, 1): 1, (2, 2): 2, (1, 1): 1}
    d = mul({(1, 0): 1, (0, 1): 1},
            {(2, 1): 1, (1, 0): 2, (0, 1): 1})
    w = mul(n, d)
    p = add((1, mul(dot(n), d)), (-1, mul(n, dot(d))), (-2, mul(n, n)))
    for a in (7, 9):
        f = add((1, mul(d, d)), (a, p))
        b = add((1, mul(w, w)), (-1, mul(dot(f), w)), (1, mul(f, dot(w))))
        verify_lower(f, {(6, 2): -17, (4, 0): F(399, 100), (3, 1): -6,
                         (2, 2): -5, (1, 3): 13, (0, 4): 1})
        verify_lower(b, {(9, 1): 7, (8, 2): -104, (7, 1): -9, (6, 2): -21})
    print("Both polynomial bounds verified for 7 <= A <= 9, 0 < c <= 0.001")


if __name__ == "__main__":
    verify()
