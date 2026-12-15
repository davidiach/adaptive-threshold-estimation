#!/usr/bin/env python3
"""Exact finite checks for adaptive threshold estimation (Python 3.8+).

Run python3 -OO paper_check.py. No inputs or third-party packages are needed.
These checks do not prove the stopping arguments or the asymptotic limits.
"""

from fractions import Fraction as F
from math import comb


def check(ok, label, *state):
    if not ok:
        raise ArithmeticError(label, *state)


def derivative_bounds(y):
    # Consecutive alternating sums enclose 1 - y phi(y). From the -y^2
    # term onward, successive absolute values have ratio at most y^2/3.
    check(0 < y <= F(7, 5), "series domain")
    term = -y*y
    total = 1 + term
    for j in range(1, 24):
        term *= -y*y / (2*j + 1)
        total += term
    return total - term, total


def constants():
    lo, hi = F("1.30692972771928"), F("1.30692972771929")
    check(derivative_bounds(lo)[0] > 0 > derivative_bounds(hi)[1], "alpha")
    check(F(".32673243") < lo/4 < hi/4 < F(".32673244"), "heat RMS")
    check(F(".43301270")**2 < F(3, 16) < F(".43301271")**2, "balance RMS")
    check(F(".10675408") < lo**2/16 < hi**2/16 < F(".10675409"), "product")
    check(F(".75455623")**2 < lo**2/3 < hi**2/3 < F(".75455624")**2, "RMS ratio")
    check(F(".43064489") < 1-hi**2/3 < 1-lo**2/3 < F(".43064490"), "work saving")
    print("1.30692972771928 < alpha < 1.30692972771929")
    print("43.064489% < asymptotic flip saving < 43.064490%")


def two_gaps():
    p, q = F(4, 5), F(1, 5)
    x, b, w = p-q, p*q, 1-p*q

    def posterior(k):
        return (p**k - q**k) / (p**k + q**k)

    def weight(n):
        return 1 + p**n + q**n

    m = posterior(2)
    extra = 2 / (p*p + q*q)
    check(x == F(3, 5) and m == F(15, 17), "drift and posterior")
    check(extra == 2*m/x == F(50, 17), "mean duration after disagreement")
    j = b*m*m / (2 + b*extra - 1/w)
    check(j == F(756, 7769), "information per flip")
    check(j/w + b*m*m == j*(2 + b*extra), "tree B information")

    # After disagreement, only the smaller gap is possible.
    v0, v1 = m*m - j*extra, m*m - j*extra + j
    check(v0 == F(225, 457) > 0 and x*x < v1 == F(4581, 7769) < 1, "values")
    u1, u2 = (1 + x*x)/2, (1 + x*m)/2
    check(u1*m*m + (1-u1)*v0 - j == v1, "continue at balance one")
    y = posterior(3)**2
    check(m*m + j - u2*y - (1-u2)*v1 == F(804564, 42923725) > 0, "stop at two")
    check(x*x*(1-y)**2 / (1-x*x*y) < j, "stop at three")

    # The score comparisons and mixing weights are affine in r = sqrt(j).
    lo, hi = F(".31194522128"), F(".31194522129")
    check(0 < lo < hi and lo*lo < j < hi*hi, "square root enclosure")
    check(weight(2)/weight(1) == w, "agreement")
    check(1-weight(3)/weight(2) == F(2, 21) < j, "mismatch after agreement")
    check(j/w + b*v0 - j == j, "indifference after one head")
    for r in (lo, hi):
        z = 2*r - x
        score2 = (p**2 - q**2 + z)/weight(2)
        score3 = (p**3 - q**3 + z)/weight(3)
        check(0 < z < 1 and 0 < score3 < score2 == r/w, "unanimous prefixes")
        check((1-x)*r > 0 and 2*b*m*m - (1-x)*score2 > 0, "mixing weights")

    inverse = (2/x + 2)/2
    check(inverse == F(8, 3) and inverse**2/16 == F(4, 9), "revealed benchmark")
    lower, upper = ((r + (1-x)/2)**2/(4*j) for r in (lo, hi))
    check(F(".6733336539") < lower < upper < F(".6733336541"), "two-gap constant")
    check(F("1.5150007") < 16*lower/inverse**2 < 16*upper/inverse**2
          < F("1.5150008"), "two-gap ratio")
    print("Two gaps: 1.5150007 < 16 C_mu / I^2 < 1.5150008")


def heat_rows(depth):
    # Include the first off-lattice parent for the raw heat equation.
    raw = {0: F(1), 2: F(-1, 3)}
    ratio = {0: F(1), 2: F(0)}
    for n in range(1, depth+1):
        m = n+1
        q = F(n % 2, m+1)
        current, scores, row = {}, {}, {}
        for s in range(n % 2, n+3, 2):
            if s >= 2:
                q = (2 + (m+2-s)*q)/(m+s)
            current[s] = (1-s*q)/m
            if s > n:
                check(current[s] < 0, "outer edge", n, s)
                break
            a, b = raw[abs(s-1)], raw[s+1]
            check(a+b == 2*current[s], "heat equation", n, s)
            check(n*(a-b) == 2*(s*current[s]+q), "parent difference", n, s)
            h = max(F(0), current[s])
            if h and s >= 2:
                check(current[s-2] > 0, "connected support", n, s)
            left, right = max(F(0), a), max(F(0), b)
            w = (left+right)/2
            check(0 <= h <= w and h <= F(1, m), "survival", n, s)
            if h < w:
                check(s > 0 and a > 0 > b, "exit parents", n, s)
            if s == 0:
                check(h == w == F(1, m), "tie survival", n)
                scores[s] = F(m*comb(n, n//2), 2**n)
            elif w:
                scores[s] = (left*ratio[abs(s-1)] + right*ratio[s+1])/(2*w)
            else:
                scores[s] = F(0)
            row[s] = h, h/w if w else F(0), scores[s]
        raw, ratio = current, scores
        ratio[n+2] = F(0)
        yield row


def lift(row, sign=1):
    # A row stores coefficients of p^k (1-p)^(n-k), with no binomial factor.
    # Appending both flips multiplies by p + (1-p), or by 2p-1 for sign=-1.
    return [a + sign*b for a, b in zip([0]+row, row+[0])]


def heat(depth):
    # Enumerate both branches at every word, merging words by head count.
    # Paid and carried scores use twice the centered score throughout.
    live, paid, source = [F(1)], [F(0)], [0]
    for n, row in enumerate(heat_rows(depth), 1):
        live, paid, source = lift(live), lift(paid), lift(source)
        if n % 2:
            j = n//2
            # (2p-1) binom(2j,j) [p(1-p)]^j enters on leaving a tie.
            source[j] -= comb(2*j, j)
            source[j+1] += comb(2*j, j)
        for k, arrival in enumerate(live):
            s = 2*k-n
            h, run, ratio = row[abs(s)]
            score = ((s > 0)-(s < 0))*ratio
            live[k] = arrival*run
            paid[k] += arrival*(1-run)*score
            check(live[k] == 2**n*h, "heat survivor", n, k)
            check(paid[k] + live[k]*score == source[k], "tie source", n, k)


def balance(depth):
    # Paid moments use s and s^2. At the cap the remaining live paths pay too.
    live, work, paid, square = [F(1)], [F(0)], [F(0)], [F(0)]
    for n in range(1, depth+1):
        cost = [a+b for a, b in zip(work, live)]  # sum of g_i for i < n
        target = lift(cost, sign=-1)
        work = lift(cost)
        live, paid, square = lift(live), lift(paid), lift(square)
        for k, arrival in enumerate(live):
            s = 2*k-n
            stop = F(s*s, n*n+s*s)
            live[k] = arrival*(1-stop)
            paid[k] += arrival*stop*s
            square[k] += arrival*stop*s*s
            check(live[k] == F(comb(n, k)**2, 2**n), "balance survivor", n, k)
            check(paid[k] + live[k]*s == target[k], "balance mean", n, k)
            check(square[k] + live[k]*s*s == 3*work[k] - 4*n*live[k],
                  "balance second moment", n, k)


if __name__ == "__main__":
    constants()
    two_gaps()
    depth = 128
    heat(depth)
    balance(depth)
    print(f"Heat and balance checks passed through depth {depth} for all p.")
