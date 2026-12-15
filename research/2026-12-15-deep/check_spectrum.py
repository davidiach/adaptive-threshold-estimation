"""Independent binomial validation of the transformed two-label moments."""

from fractions import Fraction as Q
from math import comb, isqrt

import certificate as cert
import spectrum as rule


def check(ok, *msg):
    if not ok:
        raise ArithmeticError(msg)


def direct(m, x, y):
    """Integer sums for scaled drifts x,y at a square budget, before clipping."""
    root = isqrt(m)
    check(root**2 == m, m)
    n = (m+2)//5

    def weights(j, drift):
        return [comb(j, k)*(root+drift)**k*(root-drift)**(j-k) for k in range(j+1)]

    post = weights(m-n, x)
    fresh = weights(m-n, y)
    scores = [rule.score_units(m, 2*k-m) for k in range(m+1)]
    first, second = 0, 0
    for i, count in enumerate(weights(n, x)):
        s = rule.switch_units(m, 2*i-n)
        for k, (p, q) in enumerate(zip(post, fresh)):
            mass = count*((rule.GRID-s)*p+s*q)
            first += mass*scores[i+k]
            second += mass*scores[i+k]**2
    den = (2*root)**m*rule.GRID**2
    return Q(first, den), Q(second, den*rule.GRID)


def cross(m):
    def symmetric(x, y):
        return [(a+b)/2 for a, b in zip(direct(m, x, y), direct(m, y, x))]

    n = cert.DEG
    rows = list(cert.moments(m))

    def bern(i, a):
        return comb(n, i)*a**i*(3-a)**(n-i)

    for x, y in ((0, 0), (1, 0), (2, 1), (3, 0), (3, 2), (3, 3)):
        raw = [0]*4
        for i in range(n+1):
            for j in range(n+1):
                a, b = max(i, j), min(i, j)
                h, g, v, d = rows[a*(a+1)//2+b]
                if i < j:
                    h, g = g, h
                weight = bern(i, x)*bern(j, y)
                for k, val in enumerate((h, g, v, d)):
                    raw[k] += weight*val
        p, q = symmetric(x, y)
        r, s = symmetric(x, -y)
        den = 3**(2*n)*rule.S**2*cert.SCALE**2
        for val, exact, factor in zip(raw, (p+r, p-r, q, q-s), (1, 1, 4, 2)):
            check(abs(Q(val, den*factor)-exact) < Q(1, 10**5), m, x, y)


def traces():
    for m in (256, 257, 258, 259, 260, 1000, 3007):
        n = (m+2)//5
        balance = n % 2 + 4
        a = (n+balance)//2
        cutoff = rule.switch_units(m, balance)
        check(0 < cutoff < rule.GRID, 'switch', m)
        for sign in (-1, 1):
            for label, draw in ((0, cutoff), (1, cutoff-1)):
                tape = iter([sign]*a+[-sign]*(n-a)+[sign, -sign]*m)
                labels = []

                def flip(i):
                    labels.append(i)
                    return next(tape)

                def choose(bound):
                    check(bound == rule.GRID, 'lottery')
                    return draw

                z = rule.estimate(m, flip, randrange=choose)
                check(labels == [0]*n+[label]*(m-n), 'labels', m)
                u = sign*rule.score_units(m, balance+(m-n) % 2)
                check(z == Q(rule.GRID+u, 2*rule.GRID), 'report', m)


if __name__ == '__main__':
    traces()
    for budget in (256, 289, 400):
        cross(budget)
    print("28 traces and 18 signed binomial comparisons passed.")
