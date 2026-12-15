"""Integer and rational checks for the two-label Fourier rule. See spectrum.md."""

from fractions import Fraction as Q
from math import comb, factorial, lcm, prod
from spectrum import SCORE, SWITCH, S

U = Q(3)
DEG = 50
D = 10**65
SCALE = 10**20
GRID = (81430, 9125, 3340, 1750, 1095, 765, 575, 460, 385, 335, 300, 275, 265, 260)
CAP = 31  # retain pilot frequencies through 12.4
K = 2*len(SCORE)


def check(test, why):
    if not test:
        raise ValueError(why)


def polynomial(nodes):
    """Power coefficients of the product of (x-a)."""
    p = [1]
    for a in nodes:
        p = [b-a*c for b, c in zip([0]+p, p+[0])]
    return p


def bernstein(p):
    n = len(p)-1
    return [sum(Q(comb(i, j), comb(n, j))*p[j] for j in range(i+1))
            for i in range(n+1)]


def split(v):
    a, b = [v[0]], [v[-1]]
    while len(v) > 1:
        v = [(x+y)/2 for x, y in zip(v, v[1:])]
        a.append(v[0])
        b.append(v[-1])
    return a, b[::-1]


def segments(v, n):
    if n == 0:
        yield v
    else:
        for w in split(v):
            yield from segments(w, n-1)


def lagrange(ms):
    """Interpolation in s=256/m. Bound its remainder and amplification."""
    xs = [Q(256, m) for m in ms]
    check(all(0 < x <= 1 for x in xs) and len(set(xs)) == len(xs), 'nodes')
    p = bernstein(polynomial(xs))
    error = max(abs(v) for row in segments(p, 7) for v in row)
    check(2*error < Q(1, 10**9)*prod(2-x for x in xs), 'contour error')
    columns = []
    for i, x in enumerate(xs):
        rest = xs[:i]+xs[i+1:]
        den = prod(x-y for y in rest)
        columns.append(bernstein([c/den for c in polynomial(rest)]))
    rows = list(zip(*columns))
    for block in zip(*(segments(c, 6) for c in columns)):
        check(all(sum(map(abs, row)) <= 32 for row in zip(*block)), 'Lebesgue bound')
    return rows


def power(x, y, n):
    """Coefficients of (x + y i u)^n, omitting i^j. Inputs scaled by D."""
    def mult(a, b):
        out = [0]*min(len(a)+len(b)-1, DEG+1)
        for i, c in enumerate(a):
            for j, d in enumerate(b[:len(out)-i]):
                out[i+j] += c*d
        return [v//D for v in out]
    a, b = [D], [x, y]
    while n:
        if n & 1:
            a = mult(a, b)
        n //= 2
        if n:
            b = mult(b, b)
    return a + [0]*(DEG+1-len(a))


def factor(m, n, k):
    """Characteristic function of n flips at frequency 2k/5 with drift u*3/sqrt(m)."""
    f = Q(2*k, 5)
    v = -f*f/m
    c = sum(v**j/factorial(2*j) for j in range(32))
    y = U*f/m * sum(v**j/factorial(2*j+1) for j in range(32))
    return power(int(D*c), int(D*y), n)


def coeffs(m):
    """Real and imaginary Bernstein coefficients at the pilot and final stages."""
    n = (m+2)//5
    pilot = [factor(m, n, k) for k in range(CAP+1)]
    for k in range(K+1):
        post = factor(m, m-n, k)
        cross = [0]*(DEG+1)
        for h in range(1-len(SWITCH), len(SWITCH)):
            t = k+6*h
            if abs(t) <= CAP:
                for j, y in enumerate(pilot[abs(t)]):
                    cross[j] += SWITCH[abs(h)] * (-y if t < 0 and j % 2 else y)
        keep = [x*S-y for x, y in zip(pilot[k], cross)]
        same = [sum(keep[i]*post[j-i] for i in range(j+1)) for j in range(DEG+1)]
        yield pair(same, S*D*D), pair(cross, S*D), pair(post, D)


DEN = lcm(*(comb(DEG, j) for j in range(DEG+1)))
MATRIX = [[comb(i, j)*(DEN//comb(DEG, j))*(-1)**(j//2)
           for j in range(i+1)] for i in range(DEG+1)]


def pair(p, scale):
    def part(i):
        return [sum(row[j]*p[j] for j in range(i, len(row), 2))*SCALE//(DEN*scale)
                for row in MATRIX]
    return part(0), part(1)


def square():
    """Cosine coefficients of the squared sine polynomial, scaled by 2 S^2."""
    v = [0]*(K+1)
    for i, a in enumerate(SCORE, 1):
        for j, b in enumerate(SCORE, 1):
            v[abs(i-j)] += a*b
            v[i+j] -= a*b
    return v


def moments(m):
    # Store only the triangular part. The two h terms need not coincide.
    tables = list(coeffs(m))
    a = [0]+list(SCORE)
    b = square()
    for i in range(DEG+1):
        for j in range(i+1):
            h, g, v, d = 0, 0, 0, 0
            for k, ((r, t), (x, y), (p, q)) in enumerate(tables):
                if k < len(a):
                    h += a[k]*(t[i]*SCALE + y[i]*p[j] + x[j]*q[i])
                    g += a[k]*(t[j]*SCALE + y[j]*p[i] + x[i]*q[j])
                u = y[i]*q[j]+y[j]*q[i]
                v += b[k]*((r[i]+r[j])*SCALE+x[i]*p[j]+x[j]*p[i]-u)
                d -= b[k]*u
            yield h*S, g*S, v, d


def interpolate(ms, rows):
    tables = [list(moments(m)) for m in ms]
    for row in rows:
        L = lcm(*(a.denominator for a in row))
        weights = [int(a*L) for a in row]
        den = L*S*S*SCALE*SCALE
        out = [[0]*(DEG+1) for _ in range(DEG+1)]
        ids = iter(zip(*tables))
        for i in range(DEG+1):
            for j in range(i+1):
                h, g, v, d = [sum(a*b for a, b in zip(weights, col))
                              for col in zip(*next(ids))]
                # h and g in units of den. V in units of 4 den, V++ - V+- in 2 den.
                check(max(h,g)*1000 < 496*den, ('h', i, j))
                check(d*100 > -2*den, ('V',i,j))
                out[i][j] = out[j][i] = 4*den - 4*(h+g) + v
        yield out, 4*den


def certify(grid, den):
    # Compare against 4 C^2 after reserving 0.00002 for approximation.
    # Divide by w(a)w(b) by testing four polynomial inequalities.
    n = DEG+1
    for i in range(n+1):
        for j in range(i+1):
            elt = lambda a,b: grid[a][b] if 0 <= a < n and 0 <= b < n else 0
            aa = i*j*elt(i-1,j-1)
            ab = i*(n-j)*elt(i-1,j)
            ba = (n-i)*j*elt(i,j-1)
            bb = (n-i)*(n-j)*elt(i,j)
            # U/1.996 = 750/499.
            lhs = max((aa+ab+ba+bb)*499**2, max(aa+ab, aa+ba)*750*499, aa*750**2)
            if lhs*10**6 > 1001981*499**2*n*n*den:
                raise ValueError(('margin', i, j))


def switch_bounds():
    """Chebyshev recurrence at 2x-1, subdivided in the Bernstein basis."""
    last, now = [0], [1]
    result = [0]*len(SWITCH)
    for k, a in enumerate(SWITCH):
        for j, v in enumerate(now):
            result[j] += (2 if k else 1)*a*v
        nxt = [-2*v for v in now] + [0]
        for j, v in enumerate(now):
            nxt[j+1] += 4*v
        for j, v in enumerate(last):
            nxt[j] -= v
        last, now = now, nxt if k else [-1, 2]
    for row in segments(bernstein(result), 5):
        check(min(row) >= 0 and max(row) <= S, 'invalid switch probability')


def exp_lower(a):
    check(a >= 0, 'negative exponent')
    return sum(a**j/factorial(j) for j in range(32))


def error_bounds():
    """Constants used in the analytic, series and arithmetic error estimates."""
    check(K == 24 and len(SWITCH) == 12 and CAP == 31, 'frequency ranges')
    check(2*sum(map(abs, SWITCH[1:])) + abs(SWITCH[0]) < Q(13, 10)*S, 'switch norm')
    check(sum(map(abs, SCORE)) < Q(3, 2)*S, 'sine norm')
    check(sum(map(abs, square())) < 3*S*S, 'cosine norm')
    # Below the contour the singularities are excluded by positive series.
    R = Q(1, 128)
    for p, cap, target in [(Q(1, 5), CAP, Q(6, 5)), (Q(4, 5), K, Q(1, 10))]:
        for k in range(cap+1):
            f = Q(2*k, 5)
            v = -f*f*R
            lo = sum(v**j/factorial(2*j) for j in range(12))
            hi = U*f*R*sum(v**j/factorial(2*j+1) for j in range(13))
            a = (target+p*(f*f+U*f))/(p/R+Q(2, 5))
            check((lo-hi)*exp_lower(a) > 1, 'log majorant')
    # exp(1.2) < 4 and exp(0.1) < 1.2 by splitting into 12 small steps.
    check(Q(10, 9)**12 < 4 and Q(10, 9) < Q(6, 5), 'exponential bounds')
    z = Q(4, 5)
    check(z-z**3/6+z**5/120 < Q(13, 10)*z*(1-z*z/2+z**4/24-z**6/720),
          'tangent bound')
    check(1-U**2*Q(13, 10)**2/256 >= Q(94, 100), 'attenuation')
    exponent = Q(47, 100)*Q(64, 5)**2*(Q(1, 5)-Q(2, 5*256))
    check(exp_lower(exponent)*3 > 10**7, 'high frequencies')
    check(0 < min(GRID)-2 and min(GRID)-2 >= 256 and max(GRID)+2 < 100000,
          'sample budgets')
    check(all(m % 5 == 0 for m in GRID), 'residue classes')
    check(D < factorial(64) and 2*10**5*60*3**39*10**38 < D, 'roundoff')
    tail2 = U**(2*DEG+2)/factorial(DEG+1)/(1-U**2/(DEG+2))
    check(tail2 < Q(2, 10**9)**2, 'drift tails')
    # A characteristic function uses one same-label and two cross-label factors.
    # The independent factors are multiplied only after drift truncation.
    switch = Q(13, 10)
    tau = Q(2, 10**9)+Q(1, 10**18)
    node = (1+switch)*tau + switch*(2*tau+tau*tau)
    total = 2*switch*Q(3, 10**7) + Q(20, 10**9) + 32*node
    check((1+2*switch)*4*Q(6, 5) <= 20, 'contour norm')
    check(Q(3, 2)*total < Q(2, 10**6), 'moment error')
    check(Q(499, 250)**2*257 <= 4*256, 'normalization')
    check(Q(1001981, 10**6)+Q(750, 499)**2*Q(6, 10**6) < Q(1001, 1000)**2,
          'risk reserve')


def main():
    switch_bounds()
    error_bounds()
    for residue in range(-2,3):
        ms = [m+residue for m in GRID]
        for grid, den in interpolate(ms, lagrange(ms)):
            certify(grid,den)
        print('Certified m = 5n + (%d)' % residue, flush=True)


if __name__ == '__main__':
    main()
