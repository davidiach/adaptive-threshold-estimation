"""Cross-check the tilted certificates against the sampler's stopping lottery.

Run with Python 3.10+ and the sibling 2026-12-15-universal directory.
All tests use exact coefficients, including the checks at large caps.
"""
from fractions import Fraction as Q
from itertools import cycle
from math import comb, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-15-universal"))
try:
    import tilted as t
    from aged import check
finally:
    sys.path.pop(0)


def expand(masses, scale):
    """Expand sum m_i (1+x)^i (1-x)^(n-i) by shifting one factor at a time."""
    n = len(masses) - 1
    basis = [(-1)**j * comb(n, j) for j in range(n+1)]
    out = [0]*(n+1)
    for i, mass in enumerate(masses):
        if i:
            # (1-x) * basis_i = (1+x) * basis_{i-1}.
            old = 1
            for j in range(1, n+1):
                old, basis[j] = basis[j], basis[j] + old + basis[j-1]
        out = [v + mass*b for v, b in zip(out, basis)]
    return [Q(v, scale) for v in out]


def direct(n, k):
    """Replay the lottery by head count, accruing scores when each path exits.

    After j flips the mass coefficients have common denominator 4*n*4^j.
    The two returned polynomials are scaled by 4^n, in signed drift x.
    """
    a, b, h, g, beta = t.parameters(k)
    d = lcm(*(v.denominator for v in (a, b, h, g)))
    a, b, h, g = (int(v*d) for v in (a, b, h, g))
    zden = 4*n*d
    cost = beta/2
    sq = t.D_MAX / (2*beta*zden**2)
    mixed = t.R_MAX / (2*n*beta*zden**2)
    wden = lcm(cost.denominator, sq.denominator, mixed.denominator)
    cost, sq, mixed = (int(v*wden) for v in (cost, sq, mixed))
    alive, first, width = [4*n], [0], [0]
    for j in range(1, n+1):
        def extend(row):
            return [2*(x+y) for x, y in zip([0]+row, row+[0])]

        alive, first, width = map(extend, (alive, first, width))
        for i, incoming in enumerate(alive):
            s = 2*i - j
            num, den = t.stopping(n, j, s)
            stop, rem = divmod(incoming*num, den)
            check(0 <= num < den and not rem, "lottery", n, j, i)
            alive[i] -= stop
            check(alive[i] == comb(j, i)**2 * (4*n+j+s*s), "survival", n, j, i)
            z = s*(n*d + a*j + b*s*s)
            first[i] += stop*z
            width[i] += stop*(cost*j + (sq+mixed*j)*z*z)
            if j == n:
                z = s*(n*h + g*s*s)
                first[i] += alive[i]*z
                width[i] += alive[i]*(cost*j + (sq+mixed*j)*z*z)
    f = expand(first, -2*n*zden)
    f[0] += 4**n
    return f, expand(width, 4*n*wden)


def finite():
    pairs = t.finite_pairs()
    for n in range(79, t.M):
        for k in t.KVAL:
            cap, ratio, den, f, w = next(pairs)
            check((cap, ratio) == (n, k), "coverage", n, k)
            for raw, expected in zip(direct(n, k), (f, w)):
                check([v*den for v in raw] == expected, "polynomial", n, k)
    check(next(pairs, None) is None, "additional cap")
    print("All finite score and width polynomials agree with the lottery.", flush=True)


def large():
    """Compare the truncated charts with the full polynomials at selected caps."""
    caps = (t.M, t.M+1, 150, 200, 256)
    for k in t.KVAL:
        f, w = t.components(*t.parameters(k))
        exact = {n: direct(n, k) for n in caps}
        for comps, lower, width in ((f, True, False), (f, False, False), (w, False, True)):
            terms = t.row_terms(comps, lower)
            scale = lcm(*(v.denominator for v in terms.values()))
            rows = t.pair_chart(terms, scale)
            for n in caps:
                # The chart parameter is M/(n-M). Homogeneous evaluation
                # handles n=M without division by zero.
                powers = [t.M**j * (n-t.M)**(t.DEG-1-j) for j in range(t.DEG)]

                def evaluate(row):
                    return sum(x*y for x, y in zip(row, powers))

                norm = scale*evaluate(t.chart(0, 0, 0))
                check(norm > 0, "denominator", n)
                # Undo u/U = x sqrt(n)/(2U), restoring the exact Wallis factor.
                bound = [Q(0)]*(n+1)
                for i, row in enumerate(rows):
                    v = evaluate(row)
                    check(not v or i % 2 == 1-width, "parity", n, i)
                    bound[i] = Q(v*comb(2*n, n)*n**((i+1)//2+width), norm*(2*t.U)**i)
                if not width:
                    bound[0] += 4**n
                gap = [(x-y)*(-1 if lower else 1) for x, y in zip(bound, exact[n][width])]
                check(not any(gap[:2*t.J]), "low orders", n, k, lower, width)
                # Coefficients of (1+z)^n gap(z/(1+z)) prove enclosure on [0,1].
                common = lcm(*(x.denominator for x in gap))
                ints = [int(x*common) for x in gap]
                for j in range(2*t.J, n+1):
                    check(sum(ints[i]*comb(n-i, j-i) for i in range(2*t.J, j+1)) >= 0,
                          "enclosure", n, k, lower, width, j)
    print("Large-cap chart enclosures agree with the lottery at caps", *caps, flush=True)


def mixed_calls():
    """Exercise both sides of the stop threshold and an unfinished call."""
    for m in (2048, 2066, 3314, 4096):
        n = (m+14)//26
        a, b, h, g, _ = t.parameters(Q(m+1, n))
        tape, draws, scores = [], [], []
        for label, (length, natural) in enumerate(cycle(((3, True), (n-1, True),
                                                         (n, True), (n, False)))):
            s = 0
            for j in range(1, length+1):
                x = 1 if j % 2 or j == length else -1
                x *= (-1)**label
                s += x
                tape.append((label, x))
                halt = s*s*(4*n+s*s-3*j)
                draws.append((halt+j*j*(4*n+s*s+j), halt-int(j == length and natural)))
            if len(tape) > m:
                break
            score = n + a*length + b*s*s if natural else h*n + g*s*s
            scores.append(score*s/(4*n))

        def pop(records, key):
            expected, value = next(records)
            check(key == expected, "sampler trace", m, key, expected)
            return value

        flips, stops = iter(tape[:m]), iter(draws[:m])
        y = t.estimate(m, lambda i: pop(flips, i), randrange=lambda d: pop(stops, d))
        check(next(flips, None) is None and next(stops, None) is None, "budget", m)
        check(y == Q(1, 2) + sum(scores)/len(scores), "mixed payments", m)
    print("Mixed-duration traces match all labels, draws and payments.")


if __name__ == "__main__":
    mixed_calls()
    finite()
    large()
