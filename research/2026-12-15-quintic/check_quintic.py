"""Cross-check the quintic proof with the integer masses of the actual lottery."""
from fractions import Fraction as Q
from itertools import cycle
from math import comb, lcm

import quintic as t
from quintic import check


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
    """Expand -E[Z], beta E[C]/2 and the weighted variance term, all times 4^n."""
    coeffs = t.parameters(k, Q(1, n))
    d = lcm(*(v.denominator for v in coeffs))
    a, b, h, g, e, r, p, q = (int(v*d) for v in coeffs)
    zden = 4*n*n*d
    sq = t.D / (2*t.BETA*zden**2)
    mixed = t.R / (2*n*t.BETA*zden**2)
    common = lcm(sq.denominator, mixed.denominator)
    sq, mixed = int(sq*common), int(mixed*common)
    alive, first, work, width = [4*n], [0], [0], [0]

    for j in range(1, n+1):
        def extend(row):
            return [2*(x+y) for x, y in zip([0]+row, row+[0])]

        alive, first, work, width = map(extend, (alive, first, work, width))
        for i, incoming in enumerate(alive):
            s = 2*i - j
            num, den = t.stopping(n, j, s)
            stop, rem = divmod(incoming*num, den)
            check(0 <= num < den and not rem, "lottery", n, j, i)
            alive[i] -= stop
            check(alive[i] == comb(j, i)**2 * (4*n+j+s*s), "survival", n, j, i)
            z = s*(n*n*d + n*(a*j+b*s*s) + e*j*j + r*j*s*s + p*s**4)
            first[i] += stop*z
            work[i] += stop*j
            width[i] += stop*(sq+mixed*j)*z*z
            if j == n:
                z = s*(n*n*h + n*g*s*s + q*s**4)
                first[i] += alive[i]*z
                work[i] += alive[i]*j
                width[i] += alive[i]*(sq+mixed*j)*z*z
    return (expand(first, -4*n*zden), [v*t.BETA/2 for v in expand(work, 4*n)],
            expand(width, 4*n*common))


def finite():
    pairs = t.finite_pairs()
    for n in range(t.MIN, t.M):
        for k in t.KVAL:
            cap, ratio, data = next(pairs)
            check((cap, ratio) == (n, k), "coverage", n, k)
            for raw, (scale, row) in zip(direct(n, k), data):
                check([v*scale for v in raw] == row[:n+1] and not any(row[n+1:]),
                      "polynomial", n, k)
    check(next(pairs, None) is None, "additional cap")
    print("All 166 finite polynomial triples agree with the lottery.", flush=True)


def chart():
    """Reconstruct the first 141 coefficients before truncation and rounding."""
    caps = (t.M, t.M+1, 200, t.M+t.DEG, 400)
    polys = {}
    for k, h, i, den, vals in t.chart():
        values = polys.setdefault((k, h), [])
        check(i == len(values), "degree", k, h)
        values.append((den, vals))
    for k in t.KVAL:
        for n in caps:
            exact = direct(n, k)
            for h, tau in ((564189, 126), (564190, 124)):
                wallis = Q(h, 10**6)*(1-Q(tau, 1000*n))
                powers = [(n-t.M)**i for i in range(t.DEG+2)]
                chart = polys[k, h]
                check(len(chart) == len(powers), "degree")
                norm = sum(d*x for (d, _), x in zip(chart, powers))
                check(norm > 0, "denominator", n)
                for idx, row in enumerate(exact):
                    for j in range(2*t.J+1):
                        num = sum(v[idx][j]*x for (_, v), x in zip(chart, powers))
                        val = Q(num, norm)*comb(2*n, n)*n**((j+1)//2+int(idx>0))
                        check(val == (2*t.U)**j*wallis*row[j], "chart", n, k, idx, j)
    print("Interpolated coefficients match direct laws through degree 140 at", *caps,
          flush=True)


def mixed_calls():
    """Exercise both sides of the stop threshold and an unfinished call."""
    for m in (2048, 2061, 2062, 4096, 4111, 4112, 10000):
        n = (m+13)//25
        check(n >= t.MIN and min(t.KVAL) <= Q(m+1, n) <= max(t.KVAL), "range", m)
        a, b, h, g, e, r, p, q = t.parameters(Q(m+1, n), Q(1, n))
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
            score = (n*n+n*(a*length+b*s*s)+e*length**2+r*length*s*s+p*s**4
                     if natural else h*n*n+g*n*s*s+q*s**4)
            scores.append(score*s/(4*n*n))

        def pop(records, key):
            expected, value = next(records)
            check(key == expected, "sampler trace", m, key, expected)
            return value

        for sign in (-1, 1):
            flips, stops = iter(tape[:m]), iter(draws[:m])
            y = t.estimate(m, lambda i: sign*pop(flips, i), randrange=lambda d: pop(stops, d))
            check(next(flips, None) is None and next(stops, None) is None, "budget", m)
            check(y == Q(1, 2) + sign*sum(scores)/len(scores), "mixed payments", m)
    print("Mixed-duration traces and reflections match the labels, draws and payments.")


if __name__ == "__main__":
    mixed_calls()
    finite()
    chart()
