"""Cross-check the risk identity against direct finite population calculations."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, isqrt, lcm

import deep


def direct(m, population):
    """Enumerate first-coin exits, then all possible sums on each suffix."""
    thresholds, _, _, restart = deep.RULES[m][:4]
    center = sum(p for p, d in population if d > 0) - Q(1, 2)
    mean = sum(p*d for p, d in population)

    @lru_cache(maxsize=None)
    def word(n, heads, fresh=False):
        def mass(drift):
            return ((1+drift)/2)**heads * ((1-drift)/2)**(n-heads)
        if fresh:
            return mass(mean)
        return sum(p*mass(d) for p, d in population)

    def loss(outcomes, expected_labels):
        labels = []
        tape = iter(outcomes)

        def flip(label):
            labels.append(label)
            return next(tape)

        z = deep.score(m, flip)
        if len(labels) != m or labels != expected_labels:
            raise ArithmeticError("Unexpected query order", m, outcomes)
        return (z-center)**2

    def suffix(path, s, weak):
        t = len(path)
        n = m-t
        labels = [0]*t
        if n == 0:
            return loss(path, labels)
        if weak:
            return sum(comb(n, h)*word(n, h)*loss(
                path+[1]*h+[-1]*(n-h), labels+[1]*n) for h in range(n+1))
        pair = deep.SECOND[m][0] if t == abs(s) else 0
        first = 2 if pair else 1
        n -= pair
        labels += [1]*pair+list(range(first, first+n))
        return sum(comb(pair, k)*word(pair, k)*comb(n, h)*word(n, h, True)*loss(
            path+[1]*k+[-1]*(pair-k)+[1]*h+[-1]*(n-h), labels)
                   for k in range(pair+1) for h in range(n+1))

    active = {0: (1, [])}
    risk = Q(0)
    for t in range(m+1):
        next_states = {}
        for s, (count, path) in active.items():
            minority = (t-abs(s))//2
            weak = t in restart and abs(s) == restart[t][0]
            stop = minority < len(thresholds) and t == thresholds[minority]+minority
            if weak or stop or t == m:
                risk += count*word(t, (t+s)//2)*suffix(path, s, weak)
                continue
            for sign in (-1, 1):
                old = next_states.get(s+sign, (0, []))[0]
                next_states[s+sign] = old+count, path+[sign]
        active = next_states
    return risk


def feature(m, charts, cut, x):
    """Evaluate the normalized Bernstein rows also at interior gaps."""
    n = m+1
    lo, hi, rows = next(chart for chart in charts if chart[0] <= x <= chart[1])
    v = (x-lo)/(hi-lo)
    weights = []
    for j, row in enumerate(rows):
        mass = comb(n, j)*v**j*(1-v)**(n-j)
        if lo >= cut:
            mass *= (lo+(hi-lo)*j/n)/x
        weights.append(mass/row[0])
    den = lcm(*(w.denominator for w in weights))
    values = tuple(sum(int(w*den)*a for w, a in zip(weights, col)) for col in zip(*rows))
    if values[0] != den or Q(values[1], den) != x or Q(values[2], den) != min(1, cut/x):
        raise ArithmeticError("Bernstein evaluation", m, x)
    return values


def test(m):
    thresholds, pilots = deep.RULES[m][:2]
    lengths = [m-k-j for j, k in enumerate(thresholds)]
    mult = 2*10**8*lcm(*lengths)
    cut = Q(isqrt((4*10**12)//(m+1)), 10**6)
    points = [Q(0), cut, *(Q(x, 1000) for x in deep.GRID[m]), Q(1)]
    charts = [(lo, hi, tuple(deep.rows_for_chart(m, cut, lo, hi, mult)))
              for lo, hi in zip(points, points[1:])]
    for population in (
        [(Q(2, 11), Q(1, 50)), (Q(3, 11), -Q(1, 3)),
         (Q(5, 11), Q(4, 7)), (Q(1, 11), -Q(9, 10))],
        [(Q(7, 8), -Q(1, 1000)), (Q(1, 8), Q(1))],
    ):
        rows = [feature(m, charts, cut, abs(d)) for _, d in population]
        table = [[deep.terms(a, b, mult, pilots[0][1]) for b in rows] for a in rows]
        margin = Q(0)
        for i, j, k in product(range(len(rows)), repeat=3):
            r, u, v = rows[i], rows[j], rows[k]
            d, e, f = r[0], u[0], v[0]
            a, b, x, y = table[j][k][:4]
            l, h = table[i][j], table[i][k]
            signed = d*b + r[5]*x - r[6]*y + l[4]*f + h[4]*e - l[5]*v[1] - h[5]*u[1]
            sign = 1 if population[j][1]*population[k][1] > 0 else -1
            mass = population[i][0]*population[j][0]*population[k][0]
            margin += mass*Q(d*a+sign*signed, 2*mult*deep.S**2*d*e*f)
        W = sum(p*min(1, cut/abs(d)) for p, d in population)
        if margin != (Q(50051, 100000)*W)**2 - direct(m, population):
            raise ArithmeticError("Triple identity", m, population)
    print(m, "both exact mixed-population risks match", flush=True)


if __name__ == "__main__":
    for m in deep.RULES:
        test(m)
