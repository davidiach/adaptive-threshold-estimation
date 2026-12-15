"""Finite rational checks for the positive-part heat flow estimator."""
from fractions import Fraction as F
from math import comb, prod


def check(value, *details):
    if not value:
        raise ArithmeticError(details)


class Poly(dict):
    """Polynomials in y and u with rational coefficients."""

    def __init__(self, value=0):
        super().__init__(value if isinstance(value, dict) else {(0, 0): F(value)})

    def __add__(self, other):
        p = self.copy()
        for key, c in Poly(other).items():
            p[key] = p.get(key, 0) + c
        return Poly({k: c for k, c in p.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        p = {}
        q = Poly(other)
        for (i, j), c in self.items():
            for (k, l), d in q.items():
                key = (i+k, j+l)
                p[key] = p.get(key, 0) + c*d
        return Poly(p)

    __rmul__ = __mul__

    def __pow__(self, n):
        check(n >= 0)
        return prod([self] * n, start=Poly(1))


Y = Poly({(1, 0): F(1)})
U = Poly({(0, 1): F(1)})
M = 1024
CUT = 400
SCALE = 10**22
A = F(72, 625)
B = F(11, 125)
C = F(12, 25)
BARRIERS = {
    +1: (802000, -439695, 393436, -274461, 173857, -73177, 15043),
    -1: (794000, -449653, 401000, -274845, 155975, -52355, 7446),
}


def positive(p, lo=0, hi=F(131, 100), depth=12):
    """Bernstein test on [lo,hi] x [0,1/(2M-1)], subdividing the first axis."""
    n = max(k[0] for k in p)
    m = max(k[1] for k in p)
    # First transform in u using u=x/((2M-1)*(1+x)).
    rows = [[F(0)]*(n+1) for _ in range(m+1)]
    for (i, j), c in p.items():
        for k in range(j, m+1):
            rows[k][i] += F(c * comb(m-j, k-j), (2*M-1)**j)

    def test(row, a, b, d):
        # Shift y to a+(b-a)*t. Express on [0,1] in Bernstein form.
        v = [sum(row[j] * comb(j, i) * a**(j-i) for j in range(i, n+1)) *
             (b-a)**i for i in range(n+1)]
        if all(sum(v[j]*comb(n-j, i-j) for j in range(i+1)) >= 0
               for i in range(n+1)):
            return
        check(d > 0, "Bernstein", a, b, v[0])
        test(row, a, (a+b)/2, d-1)
        test(row, (a+b)/2, b, d-1)

    for row in rows:
        test(row, F(lo), F(hi), depth)


def barriers():
    y = Y
    r = 1-U
    h = U*(2-U)
    series = [F((-1)**i, prod(range(1, 2*i+2, 2))) * y**(2*i) for i in range(10)]
    p_lo, p_hi = sum(series)-h, sum(series[:-1])+h
    positive(1-y**2*p_hi, hi=F(13, 10))
    positive(y**2*p_lo-1, lo=F(131, 100), hi=F(14, 10))
    for sign, coeff in BARRIERS.items():
        b = Poly()
        avg = Poly()
        slope = Poly()
        for i, v in enumerate(coeff):
            c = F(v, 10**6)
            b += c*y**i
            for j in range(i+1):
                term = c * r**(6-i) * comb(i, j) * y**(i-j) * h**(j//2)
                if j % 2:
                    slope -= term
                else:
                    avg += term
        # avg = r^5 * (b_- + b_+)/2, slope = r^5 * (b_- - b_+)/(2t).
        diff = r**5*b - avg
        check(all(j > 0 for (i, j) in diff))
        delta = Poly({(i, j-1): c for (i, j), c in diff.items()})
        for p in (p_lo, p_hi):
            positive(sign*(r**2*(1-y**2*p)*delta -
                           y*(1+(1-y**2)*p)*(2-U)*slope))
        if sign < 0:
            positive(slope)
            positive(32*(2-U)*slope-delta)
            positive(b-F(569, 1000))
        else:
            positive(delta)
            positive(F(59, 100)-b, lo=F(123, 100))
    check((F(131, 100)+F(1, 32))*(A+B) <= C*F(569, 1000))
    check(F(59, 100)**2/4 <= B)
    check(C**2 == 2*A)
    check(F(794, 1000)**2 < F(7, 11))
    check((M+1)*F(comb(M, M//2), 2**M)**2 < F(802, 1000)**2)
    print("All barrier inequalities passed.")


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def finite():
    # State maps nonnegative s to (surviving fair mass, lower and upper
    # bounds on the ratio, in units of 1/SCALE). A tie is recharged.
    state = {0: (F(1), SCALE, SCALE)}
    fair_tie = F(1)
    poly = [0]
    for n in range(1, M+1):
        m = n+1
        if n % 2 == 0:
            fair_tie *= F(n-1, n)
        new = {}
        q = F(n % 2, n+2)
        if n <= CUT:
            poly = [2*v + w for v, w in zip(poly+[0], [0]+poly)]
        for s in range(n % 2, n+1, 2):
            if s > 1:
                q = (2+(m+2-s)*q)/(m+s)
            h = max(F(0), (1-s*q)/m)
            l, r = (state.get(j, (F(0), 0, 0)) for j in (abs(s-1), s+1))
            w = (l[0]+r[0])/2
            check(w >= h, n, s)
            if w == 0:
                # q(s) >= 1/s propagates to all later s of the same parity.
                check(s > max(state) and s > 0, n, s)
                break
            lo = floor((l[0]*l[1]+r[0]*r[1])/(2*w))
            hi = ceil((l[0]*l[2]+r[0]*r[2])/(2*w))
            if s == 0:
                check(h == w and h == 1/F(m))
                lo = floor(m*fair_tie*SCALE)
                hi = ceil(m*fair_tie*SCALE)
            if h > 0:
                new[s] = h, lo, hi
            if h == w:
                continue
            check(s > 0 and lo > 0)
            if n > CUT:
                check(F(hi, 2*SCALE)**2 <= B*n and (A+B)*s <= C*F(lo, SCALE), n, s)
            else:
                # R(d) at d=x/(2*(2+x)), denominator (2+x)^(n+1).
                a = ceil((w-h)*(F(hi, 2*SCALE)**2-B*n)*SCALE)
                b = ceil((w-h)*((A+B)*s-C*F(lo, SCALE))*SCALE)
                k, j = (n+s)//2, (n-s)//2
                for i in range(k+1):
                    plus = comb(k, i)+comb(j, i)
                    minus = comb(k, i)-comb(j, i)
                    poly[i] += (2*b*minus) << n
                    if i+1 == len(poly):
                        poly.append(0)
                    poly[i+1] += (a*plus+b*minus) << n
        state = new
        if m == M:
            for s, (_, lo, hi) in state.items():
                for sign, coeff in BARRIERS.items():
                    value = 32*sum(c*F(s, 32)**j for j, c in enumerate(coeff))/10**6
                    check(sign*(value-F(hi if sign > 0 else lo, SCALE)) >= 0, n, s)
    check(all(v <= 0 for v in poly))
    print("All finite flow checks passed.")


if __name__ == "__main__":
    finite()
    barriers()
