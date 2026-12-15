"""Compare the triple formula with direct sampling risks for mixed populations."""
from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt, lcm

import window as w


def count_mass(n, heads, mean):
    p = (1 + mean) / 2
    return comb(n, heads)*p**heads*(1-p)**(n-heads)


def direct(m, atoms):
    """Propagate all live first-coin balances and integrate each suffix."""
    thresholds, pilots, stay, restart, _, _ = w.RULES[m]
    target = sum(prob for prob, x in atoms if x > 0) - Q(1, 2)
    drift = sum(prob*x for prob, x in atoms)

    def loss(z):
        return (z-target)**2

    def payoff(n, s, values):
        return Q(values[(n-abs(s))//2]*(1 if s > 0 else -1), w.S) if s else Q(0)

    def fresh_loss(z, b, n):
        return sum(count_mass(n, i, drift)*loss(z+Q(b*(2*i-n), n*w.S)) for i in range(n+1))

    def exit_loss(j, s):
        n = m-j
        if not n:
            return loss(payoff(m, s, stay))
        if j in restart and abs(s) == restart[j][0]:
            return sum(prob*count_mass(n, i, x)*loss(payoff(n, 2*i-n, restart[j][1]))
                       for prob, x in atoms for i in range(n+1))
        k = (j-abs(s))//2
        if k >= len(pilots) or j != thresholds[k]+k:
            return None
        a, b = pilots[k]
        sign = 1 if s > 0 else -1
        if m in w.SECOND and k == 0:
            same, split, extra = w.SECOND[m]
            return sum(prob*count_mass(2, i, x)*
                       fresh_loss(Q(sign*(split if i == 1 else same)+extra*(i-1), w.S), b, n-2)
                       for prob, x in atoms for i in range(3))
        return fresh_loss(Q(sign*a, w.S), b, n)

    risk = Q(0)
    for prob, x in atoms:
        live = {0: prob}
        for j in range(1, m+1):
            nxt = {}
            for s, weight in live.items():
                for step in (1, -1):
                    v = s+step
                    nxt[v] = nxt.get(v, 0) + weight*(1+step*x)/2
            live = {}
            for s, weight in nxt.items():
                end = exit_loss(j, s)
                if end is None:
                    live[s] = weight
                else:
                    risk += weight*end
    return risk


def test(m):
    thresholds, pilots = w.RULES[m][:2]
    lengths = [m-k-j for j, k in enumerate(thresholds)]
    if m in w.SECOND:
        lengths.append(lengths[0]-2)
    mult = 2*10**8*lcm(*lengths)
    c = Q(isqrt((4*10**12)//(m+1)), 10**6)
    points = [c, *(Q(x, 1000) for x in w.GRID[m]), Q(1)]
    endpoints = {Q(row[1], row[0]): row for row in w.rows(m, mult)}
    rows = [endpoints[x] for x in points]
    masses = [Q(2, 11), Q(3, 11), Q(5, 11), Q(1, 11)]
    for signs in [(1, -1, 1, -1), (1, 1, -1, 1)]:
        atoms = [(p, x*s) for p, x, s in zip(masses, points, signs)]
        W = sum(p*c/x for p, x in zip(masses, points))
        margin = Q(0)
        for i, j, k in product(range(4), repeat=3):
            r, u, v = rows[i], rows[j], rows[k]
            d, e, f = r[0], u[0], v[0]
            a, b, x, y, _, _ = w.terms(u, v, mult, pilots[0][1])
            l = w.terms(r, u, mult, pilots[0][1])
            h = w.terms(r, v, mult, pilots[0][1])
            signed = d*b + r[5]*x - r[6]*y + l[4]*f + h[4]*e - l[5]*v[1] - h[5]*u[1]
            margin += masses[i]*masses[j]*masses[k]*Q(
                d*a + signs[j]*signs[k]*signed, 2*mult*w.S**2*d*e*f)
        if margin != (Q(50051, 100000)*W)**2-direct(m, atoms):
            raise ArithmeticError("triple identity", m, signs)


if __name__ == "__main__":
    for m in range(39, 44):
        test(m)
    print("All ten mixed-law risks match the uncorrected triple formula.")
