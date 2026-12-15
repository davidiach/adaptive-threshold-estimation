"""Two-label estimator and exact certificate for the finite windows.

Run python3 -OO finite.py with Python 3.10 or later. No external packages.
"""
from fractions import Fraction as Q
from math import comb, isqrt

D, S, G = 10**6, 10**7, 10**9
ORDER = 62


def check(test, *msg):
    if not test:
        raise ArithmeticError(msg)


def pilot(m):
    """Round the pilot size and threshold, matching their parities."""
    j = (27*m+64)//128
    h = (isqrt(206**2*j)+100)//200
    j += (j-h) % 2
    return j, [i for i in range(j+1) if abs(2*i-j) < h]


def clip_height(m):
    """Height of the signed score, in hundredths."""
    if m <= 45 or 55 <= m <= 69:
        return 74
    if m <= 79:
        return 77
    if 93 <= m <= 109:
        return 78
    return 79 if m < 256 else 80


def score(m, k):
    """Odd signed score for k heads, in units of 1/S."""
    if 2*k < m:
        return -score(m, m-k)
    r = isqrt(196*D**2//(25*m))
    a = (D+r)**k * (D-r)**(m-k)
    b = (D-r)**k * (D+r)**(m-k)
    return min(clip_height(m)*S//100, S*(a-b)//(126*D**m+a+b))


def estimate(m, flip):
    """Use exactly m signed flips, starting on label 0 and possibly using 1."""
    if type(m) is not int or not 39 <= m <= 256:
        raise ValueError("39 to 256 flips required")

    def heads(label, n):
        out = 0
        for _ in range(n):
            x = flip(label)
            if type(x) is not int or x not in (-1, 1):
                raise ValueError("signed flips required")
            out += int(x == 1)
        return out

    j, switch = pilot(m)
    i = heads(0, j)
    k = i + heads(int(i in switch), m-j)
    return Q(S + score(m, k), 2*S)


def powers(row):
    """Expand sum row[i] (1+x)^i (1-x)^(n-i)."""
    n = len(row)-1
    basis = [(-1)**i * comb(n, i) for i in range(n+1)]
    out = [0]*(n+1)
    for i, v in enumerate(row):
        if i:
            # (1-x) times the next basis polynomial is (1+x) times the last.
            prev = 1
            for k in range(1, n+1):
                prev, basis[k] = basis[k], basis[k]+basis[k-1]+prev
        out = [a+v*b for a, b in zip(out, basis)]
    return out


def linear(row, a, b):
    return [a*x+b*y for x, y in zip(row+[0], [0]+row)]


def rows(m, loss):
    """Bernstein coefficients of the separated factors of the two tests."""
    j, switch = pilot(m)
    n = m-j
    tau = isqrt(4*D**2//(m+1))
    top = isqrt(9*D**2//m)+1
    check((m+1)*tau**2 <= 4*D**2 and m*top**2 >= 9*D**2, "range", m)
    check(0 < tau < top <= min(D, 2*tau), "weight", m)
    ranges = [(0, tau), (tau, top)] if loss else [(0, top)]

    def bern(coeff, den):
        # The dropped powers contribute at most 1/G in total.
        l = len(coeff)-1
        tail = sum(abs(c)*top**i*D**(l-i) for i, c in enumerate(coeff) if i > ORDER)
        check(G*tail <= den*D**l, "tail", m)
        coeff = (coeff+[0]*(ORDER+1))[:ORDER+1]
        answer = []
        for a, b in ranges:
            # Horner expansion at x=(a+b*z)/(D*(1+z)).
            row = [coeff[-1]]
            for d, c in enumerate(reversed(coeff[:-1]), 1):
                row = linear(row, a, b)
                if c:
                    v = c*D**d
                    row = [x+v*comb(d, i) for i, x in enumerate(row)]
            w = den*D**ORDER
            if loss:
                # The reciprocal modulus bound is affine on this interval.
                row = linear(row, max(tau, a), max(tau, b))
                w *= tau
            answer.extend(G*v//(w*comb(len(row)-1, i)) for i, v in enumerate(row))
        return answer

    z = [score(m, k) for k in range(m+1)]
    pay = [(S-v)**2 for v in z] if loss else z
    den = S**2 if loss else S
    stay = [comb(m, i) for i in range(m+1)]
    p, q = [], []
    for i in switch:
        p.append(powers([comb(j, i) if i == k else 0 for k in range(j+1)]))
        q.append(powers([comb(n, k)*pay[k+i] for k in range(n+1)]))
        for k in range(n+1):
            stay[i+k] -= comb(j, i)*comb(n, k)
    check(min(stay) >= 0 and switch == [j-i for i in reversed(switch)], "split", m)
    a = [bern(powers([x*y for x, y in zip(stay, pay)]), den*2**m)]
    b = [bern([1], 1)]
    for x, y, t, u in zip(p, q, reversed(p), reversed(q)):
        a.append(bern(x, 2**j))
        if loss:
            b.append(bern(y, den*2**n))
        else:
            b.append(bern([v-w for v, w in zip(y, u)], den*2**n))
            a.append(bern(y, den*2**n))
            b.append(bern([v+w for v, w in zip(x, t)], 2**j))
    return list(zip(*a)), list(zip(*b))


def upper(a, b):
    """Upper bound on a product if each integer has absolute error at most 3."""
    return a*b + 3*(abs(a)+abs(b)+3)


def verify(m):
    z = [score(m, i) for i in range(m+1)]
    check(z == [-v for v in reversed(z)] and z == sorted(z), "shape", m)
    rate = Q(500455 if m == 256 else 500470, 10**6)
    for loss in (False, True):
        a, b = rows(m, loss)
        limit = int(8*rate**2*G**2) if loss else G*G
        for i, x in enumerate(a):
            for j in range(i if loss else 0, len(b)):
                y = b[j]
                q = sum(upper(s, t) for s, t in zip(x, y))
                if loss:
                    q += sum(upper(s, t) for s, t in zip(a[j], b[i]))
                else:
                    q += upper(x[0], y[0])
                check(q < limit, "coefficient", m, loss, i, j, q, limit)


def trace(m):
    """Test both sides of the switching threshold and their sign reversals."""
    j, switch = pilot(m)
    for i, label in ((max(switch), 1), (max(switch)+1, 0)):
        for sign in (-1, 1):
            labels = []
            tape = iter([sign]*i + [-sign]*(j-i) + [sign]*(m-j))

            def flip(index):
                labels.append(index)
                return next(tape)

            result = estimate(m, flip)
            check(labels == [0]*j + [label]*(m-j), "labels", m)
            check(result == Q(S+sign*score(m, i+m-j), 2*S), "payment", m)


if __name__ == "__main__":
    for budget in range(39, 257):
        trace(budget)
        verify(budget)
    print("All 218 budgets passed the sign, loss and sampler checks.")
