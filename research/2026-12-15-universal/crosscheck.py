"""Regression tests for the cubic certificate via independent moment recurrences.

All comparisons are of integer coefficients. No floating-point sampling is used.
"""
from fractions import Fraction as Q
from math import comb, lcm

import cubic
from aged import check


def direct_walk():
    """Forward probabilities by head count, in powers of x=2d, scaled by 4^n."""
    alive = [[1]]
    moments = {(r, q): [0] for r in range(7) for q in range(4)}
    for n in range(1, 120):
        survivors, stops = [], []
        for i in range(n + 1):
            # Extend by a head or tail, then apply the actual stopping lottery.
            head = [0] + alive[i-1] + [0] if i else [0]*(n+2)
            tail = [0] + alive[i] + [0] if i < n else [0]*(n+2)
            incoming = [2*(head[j]+head[j+1]+tail[j+1]-tail[j]) for j in range(n+1)]
            divisor = n*n + (2*i-n)**2
            row = [k*n*n//divisor for k in incoming]
            check(all(x*n*n == y*divisor for x, y in zip(incoming, row)), n, i)
            survivors.append(row)
            stops.append([v-w for v, w in zip(incoming, row)])
        alive = survivors

        def total(rows, r):
            weights = [(2*i-n)**r for i in range(n+1)]
            return [sum(x*y for x, y in zip(column, weights)) for column in zip(*rows)]

        for r in range(7):
            stopped = total(stops, r)
            for q in range(4):
                moments[r, q] = [4*x + y*n**q for x, y in zip(moments[r, q]+[0], stopped)]
        if n >= 2:
            yield moments, [total(alive, r) for r in range(3)]


def combine(terms, scale):
    common = lcm(*(c.denominator for c, _ in terms))
    out = [0] * len(terms[0][1])
    for coeff, row in terms:
        check(len(row) == len(out), "length")
        scaled = int(coeff*common)
        out = [x+y*scaled for x, y in zip(out, row)]
    check(all(x*scale % common == 0 for x in out), "scaling")
    return [v*scale//common for v in out]


def finite():
    pairs = cubic.finite_pairs()
    for n, (moments, survivors) in enumerate(direct_walk(), 2):
        for p in range(24*n-12, 24*n+12):
            cap, budget, scale, f, w = next(pairs)
            check((cap, budget) == (n, p), "coverage", n, p)
            a, b, h, beta = cubic.parameters(n, p)
            k = Q(p, n)
            D = 1 + ((1+Q(2, n))/3 + Q(3, 1000))/(k-2)
            R = 1/(k-3)
            bias = combine([(-Q(1, 2), moments[1, 0]), (-a/(2*n), moments[1, 1]),
                            (-b/(2*n), moments[3, 0]), (-h/2, survivors[1])], scale)
            bias[0] += scale*4**n
            cost = [x+n*y for x, y in zip(moments[0, 1], survivors[0])]
            terms = [(beta/2, cost), ((D+R)*h*h/(32*beta), survivors[2])]
            for i in range(3):
                for j in range(3-i):
                    r = 2*j+2
                    coeff = comb(2, i)*comb(2-i, j)*(a/n)**i*(b/n)**j
                    terms.extend([(coeff*D/(32*beta), moments[r, i]),
                                  (coeff*R/(32*n*beta), moments[r, i+1])])
            check(f == bias and w == combine(terms, scale), "finite pair", n, p)
    check(next(pairs, None) is None, "additional budget")
    print("All 2,832 finite polynomial pairs agree with direct stopping lotteries.", flush=True)


def taylor_walk(last):
    """Expand capped and surviving moments through depth 245.

    Work in powers of x=2d scaled by 4^n. Truncate the survival probability
    at degree 2*last in its recurrence. Higher moments then propagate this
    truncation by the one-step update, bypassing the series product formulas.
    """
    size = 113
    zero = [0]*size
    alive = [zero[:] for _ in range(7)]
    alive[0][0] = 1
    prev = zero[:]
    capped = {(r, q, False): zero[:] for r in range(7) for q in range(5-r//2)}
    for n in range(1, 246):
        def step(r, survive):
            # Incoming moment of S^r, or incoming X*S^(r-1) for the new flip X.
            out = [0]*size
            for j in range(r if survive else r+1):
                k = comb(r-int(survive), j)
                row = alive[j] if (r-j) % 2 == 0 else [0]+alive[j][:-1]
                out = [v+k*w for v, w in zip(out, row)]
            return out

        for r in range(7):
            incoming = step(r, False)
            for q in range(5-r//2):
                key = r, q, False
                capped[key] = [4*(v+w*n**q-z*(n-1)**q)
                               for v, w, z in zip(capped[key], incoming, alive[r])]
        raw = [(4*n-2)*v-4*(n-1)*w for v, w in zip(alive[0], [0, 0]+prev)]
        check(all(k % n == 0 for k in raw[:2*last+1]), "survival", n)
        g = [k//n if j <= 2*last else 0 for j, k in enumerate(raw)]
        prev = alive[0]
        alive = [g] + [[2*n*v for v in step(r, True)] for r in range(1, 7)]
        if n >= 120:
            yield {**capped, **{(r, 0, True): v for r, v in enumerate(alive)}}


def central():
    tests = []
    for p in (2868, 2892):
        means, width = cubic.components(*cubic.parameters(120, p), cubic.D_MAX, cubic.R_MAX)
        for coeffs, lower, sd in [(width, False, True), (means, False, False), (means, True, False)]:
            terms = cubic.row_terms(coeffs, lower)
            scale = lcm(*(q.denominator for q in terms.values()))
            chart = cubic.pair_chart(terms, scale)
            check(len(chart) == 113 and all(len(row) == 126 for row in chart), "chart size")
            check(not any(map(any, chart[1::2] if sd else chart[::2])), "parity")
            tests.append((coeffs, lower, sd, scale, chart))

    for n, rows in enumerate(zip(taylor_walk(52), taylor_walk(53)), 120):
        # Homogeneous evaluation at z=120/(n-120), also valid at the endpoint.
        powers = [120**i*(n-120)**(125-i) for i in range(126)]

        def evaluate(row):
            return sum(x*y for x, y in zip(powers, row))

        norm = evaluate(cubic.chart(0, 0, 0))
        check(norm > 0, "denominator", n)
        for coeffs, lower, sd, scale, chart in tests:
            weights = {k: v/n**((k[0]-(2 if sd else 1))//2+k[1]) for k, v in coeffs.items()}
            D = lcm(*(a.denominator for a in weights.values()))
            exact = [0]*113
            for key, v in weights.items():
                row = rows[int((v > 0) == lower)][key]
                factor = int(v*D)
                exact = [x+factor*y for x, y in zip(exact, row)]
            for i, row in enumerate(chart):
                numerator = exact[i]*7**i
                denominator = D*comb(2*n, n)*n**((i+1)//2+int(sd))
                check(numerator*norm*scale == evaluate(row)*denominator, "chart", n, i, sd, lower)
    print("All six large-cap expressions match the Taylor recurrence at depths 120–245.", flush=True)


if __name__ == "__main__":
    finite()
    central()
