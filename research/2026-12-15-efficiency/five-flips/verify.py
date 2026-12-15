"""Five-flip minimax certificates. Run with Python 3.10+ and no dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt, prod


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


class Interval:
    """Closed rational intervals. Only division by positive intervals is used."""

    def __init__(self, lo, hi=None):
        self.lo = Q(lo)
        self.hi = self.lo if hi is None else Q(hi)
        check(self.lo <= self.hi, 'reversed interval')

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        y = box(other)
        return Interval(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        y = box(other)
        products = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = box(other)
        check(y.lo > 0, 'nonpositive denominator')
        return self * Interval(1/y.hi, 1/y.lo)

    def magnitude(self):
        return max(abs(self.lo), abs(self.hi))


def box(x):
    return x if isinstance(x, Interval) else Interval(x)


def around(x, eps):
    return Interval(x-eps, x+eps)


scale = 10**45
s = isqrt(6*scale*scale)
a = 1 - Interval(Q(s, 3*scale), Q(s+1, 3*scale))
eps = Q(1, 10**22)
zero = box(0)


def rows(t):
    """For each payment, (R, R', R'', H, H', H'')."""
    u = 1-t
    return [
        (1, 0, 0, (1+15*t)/16, Q(15, 16), 0),
        (u/2, Q(-1, 2), 0, (1+3*t)/4, Q(3, 4), 0),
        (u/4, Q(-1, 4), 0, (1+t*t)/2, t, 1),
        (u/8, Q(-1, 8), 0, 1, 0, 0),
        (u*u/4, -u/2, Q(1, 2), 1, 0, 0),
    ]


def loss(t, z):
    """P, P', P'', gradient_z P and gradient_z P', holding z fixed."""
    p, dp, ddp = Q(1, 4), 0, 0
    g, dg = [], []
    for y, (r, dr, ddr, h, dh, ddh) in zip(z, rows(t)):
        v = h*y*y - t*y
        dv = dh*y*y - y
        p += r*v
        dp += dr*v + r*dv
        ddp += ddr*v + 2*dr*dv + r*ddh*y*y
        g.append(r*(2*h*y-t))
        dg.append(dr*(2*h*y-t)+r*(2*dh*y-1))
    return p, dp, ddp, g, dg


def known(t, a=a):
    z = [t/(2*row[3]) for row in rows(t)]
    p, dp, *_ = loss(t, z)
    w = 1-a*t
    return dp*w+2*a*p, p/(w*w)


def common(r, b):
    """F and its full Jacobian in (r,b), including the derivative of z."""
    z, dzr, dzb = [], [], []
    for row0, (u, du, _, h, dh, _) in zip(rows(zero), rows(r)):
        d = row0[0]*row0[3] + b*u*h
        y = b*r*u/(2*d)
        z.append(y)
        dzr.append((b*(u+r*du)/2-y*b*(du*h+u*dh))/d)
        dzb.append((r*u/2-y*u*h)/d)
    p0, _, _, g0, _ = loss(zero, z)
    p, dp, ddp, g, dg = loss(r, z)
    w = 1-a*r
    f = [p-p0*w*w, dp+2*a*p0*w]
    jac = [[f[1], zero], [ddp-2*a*a*p0, zero]]
    for j, dz in enumerate((dzr, dzb)):
        for i, d in enumerate(dz):
            jac[0][j] += (g[i]-g0[i]*w*w)*d
            jac[1][j] += (dg[i]+2*a*g0[i]*w)*d
    return f, jac, z, p0


def common_root():
    r0 = Q('0.54804287030084340041710184208046855')
    b0 = Q('0.02580615175504384314928303476384941')
    r, b = around(r0, eps), around(b0, eps)
    f0 = common(box(r0), box(b0))[0]
    _, jac, z, value = common(r, b)
    mat = [[166, -98], [Q('-8.19'), Q('4.39')]]
    check(mat[0][0]*mat[1][1] != mat[0][1]*mat[1][0], 'singular matrix')
    for i, row in enumerate(mat):
        residual = sum(row[k]*f0[k] for k in range(2)).magnitude()
        lipschitz = sum((int(i == j)-sum(row[k]*jac[k][j] for k in range(2))).magnitude()
                        for j in range(2))
        check(residual + eps*lipschitz < eps, 'fixed point not enclosed')
    check(all(y.lo > 0 for y in z), 'negative score')
    A, B, C, D, E = z
    check((A+B/2+C/4+D/8+E/4).hi < Q(1, 4), 'score sum')
    check((A*(1-A)/2-B/2-C/4-D/8-E/2).lo > 0, 'endpoint comparison')
    check((-C*C/8-E/4).hi < 0, 'cubic sign')
    return r, b, value


def bellman(t, fair_weight, mixture_weight):
    """Certify the claimed policy against every fresh or revisit decision."""
    def leaf(state):
        def likelihood(sign):
            return fair_weight + mixture_weight*prod(
                1-t+t*(2**n if j == sign*n else 0) for n, j in state)
        u, v = likelihood(1), likelihood(0)
        return u*v/(2*(u+v))

    def children(state, move):
        rest = list(state)
        n, j = move
        if n:
            rest.remove(move)
        return [tuple(sorted(rest+[(n+1, j+i)])) for i in range(2)]

    def actions(state):
        return {move: sum(opt(child) for child in children(state, move))/2
                for move in set(state) | {(0, 0)}}

    @lru_cache(None)
    def opt(state):
        if sum(n for n, j in state) == 5:
            return leaf(state)
        values = list(actions(state).values())
        return Interval(min(v.lo for v in values), min(v.hi for v in values))

    @lru_cache(None)
    def audit(state):
        if sum(n for n, j in state) == 5:
            return
        live = [(n, j) for n, j in state if j in (0, n)]
        check(len(live) <= 1, 'unexpected live coins')
        two_fresh = any(n == 3 and j in (1, 2) for n, j in state)
        choice = live[0] if live and not two_fresh else (0, 0)
        values = actions(state)
        for move, value in values.items():
            if move != choice:
                check(values[choice].hi < value.lo, f'policy ambiguity at {state}')
        for child in children(state, choice):
            audit(child)

    audit(())
    return opt(())


def bracket(value, lower, upper):
    check(Q(lower)**2 < value.lo <= value.hi < Q(upper)**2, 'decimal enclosure')
    print(f'{lower} < coefficient < {upper}')


def all_budgets():
    # The known-law squared upper bound is convex in a, while each of
    # these two weighted Bayes lower bounds is concave in a.
    centers = {105: 625279, 145: 906358, 185: 1216794}
    r = box(Q(3, 5))
    h = Q(1, 32)
    for left, right, b in [(105, 145, Q(3, 200)), (145, 185, Q(1, 50))]:
        bayes = bellman(r, 1, b)
        for endpoint in (left, right):
            slope = Q(endpoint, 1000)
            t = around(Q(centers[endpoint], 10**8), Q(1, 10**7))
            check(0 < t.lo < t.hi < h, 'fixed-budget root range')
            check(known(box(t.lo), slope)[0].lo > 0 and
                  known(box(t.hi), slope)[0].hi < 0, 'fixed-budget root')
            small = known(t, slope)[1].hi
            large = (Q(1, 4)-h/6+(1+15*h)/576)/(1-slope*h)**2
            lower = bayes/(1+b*(1-slope*r)*(1-slope*r))
            check(lower.lo-max(small, large) > Q(7, 10**6), 'price of adaptation')
    print('Squared coefficient gap exceeds 0.000007 at every 5 <= B < 6')


def main():
    mid = Q('0.0120459757988541648950823739431464')
    t = around(mid, eps)
    check(0 < t.lo < t.hi < Q(1, 32), 'known root range')
    check(known(box(t.lo))[0].lo > 0 and known(box(t.hi))[0].hi < 0, 'known root')
    value = known(t)[1]
    direct = bellman(t, 0, 1)/((1-a*t)*(1-a*t))
    print('Known law')
    for bound in (value, direct):
        bracket(bound, '0.50051400053413317', '0.50051400053413318')
    r, b, value = common_root()
    check(0 < r.lo < r.hi < 1 and b.lo > 0, 'common root range')
    direct = bellman(r, 1, b)/(1+b*(1-a*r)*(1-a*r))
    print('Common rule')
    for bound in (value, direct):
        bracket(bound, '0.50054771533217610', '0.50054771533217611')
    all_budgets()


if __name__ == '__main__':
    main()
