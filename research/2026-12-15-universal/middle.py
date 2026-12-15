"""Exact Bernstein certificate and sampler for the rules in middle.md."""

from fractions import Fraction
from math import comb, gcd, isqrt, lcm

S = 10**7
C = 5005100

# m: (initial pilot length, pairs of pilot pays, follow pays, restart rows).
# Payments are integers in units of 1/S.
RULES = {
    16: (14, [(2003969, 643464)],
         [0, 3342407, 2332596, 774464, 176476, 36130, 7213, 1371],
         [
             [3626532, 2708346, 993403, 235448, 48606, 9721, 1849],
         ]),
    17: (15, [(1903857, 738446)],
         [0, 3068324, 2826485, 1182253, 302318, 65446, 13614, 2782, 463],
         [
             [3516949, 3267660, 1536364, 418320, 91579, 18987, 3868, 625],
         ]),
    18: (15, [(1959046, 745900)],
         [0, 2652128, 3135683, 1689477, 504981, 117774, 25733, 5529, 1138],
         [
             [3574466, 3563775, 2195020, 735433, 178136, 39148, 8386, 1701],
         ]),
    19: (15, [(2070633, 724994)],
         [0, 2149437, 3211163, 2235769, 809934, 205637, 46836, 10395, 2280, 394],
         [
             [3477930, 3668506, 2850937, 1196612, 325131, 75325, 16763, 3665, 627],
         ]),
    20: (15, [(1714796, 1103129), (2269518, 1076732)],
         [0, 0, 3285499, 2727475, 1210252, 354676, 88600, 21064, 4983, 1087],
         [
             [3350769, 3426785, 2994803, 1438451, 443542, 112532, 27040, 6268, 1435],
             [4308999, 3311037, 1758438, 575533, 149838, 36615, 8598, 1896],
         ]),
    21: (15, [(1779802, 1141541), (2089814, 1029134)],
         [0, 0, 3050270, 3120124, 1715714, 575807, 153444, 38171, 9260, 2263, 343],
         [
             [3380109, 3194986, 3370635, 2005291, 715507, 194482, 48511, 11754, 2774, 524],
             [4328125, 3642109, 2369304, 922046, 258531, 65038, 15775, 3914, 683],
         ]),
    22: (15, [(1907099, 1179088), (1980512, 855995)],
         [0, 0, 2687660, 3294282, 2277511, 924049, 274502, 72965, 18776, 4776, 1094],
         [
             [3262279, 2950589, 3536672, 2539015, 1088462, 331818, 88701, 22753, 5744, 1369],
             [3696106, 3764471, 2854953, 1322822, 417731, 113326, 28982, 7296, 1746],
         ]),
    23: (15, [(1810994, 1337444), (1770409, 1357045)],
         [0, 0, 2440774, 3424684, 2797635, 1382267, 473448, 137608, 37888, 10252, 2696, 538],
         [
             [3076938, 2804291, 3602954, 2887047, 1432751, 493000, 142933, 39190, 10574, 2783, 547],
             [3558084, 3753317, 2989426, 1509775, 524141, 152683, 41671, 11184, 2956, 586],
             [3690989, 3144539, 1607274, 571559, 166437, 45822, 12190, 3331, 637],
         ]),
    24: (15, [(1824779, 1284587), (1810562, 1257051)],
         [0, 0, 2090159, 3265815, 3163354, 1914950, 756272, 235436, 67200, 18621, 5128, 1309],
         [
             [2902798, 2785292, 3430708, 3243615, 1931726, 760042, 237232, 67802, 18804, 5152, 1315],
             [3189026, 3240876, 3124225, 1917092, 759058, 237041, 67845, 18905, 5174, 1328],
             [3275577, 2947307, 1843885, 752192, 236628, 67864, 18902, 5204, 1333],
             [3297742, 1932328, 728713, 234561, 67730, 18906, 5208, 1335],
         ]),
    25: (14, [(1800645, 1642891), (1863442, 1102723), (1781300, 1016948)],
         [0, 0, 0, 3451517, 3446300, 2298154, 994505, 325744, 95821, 26983, 7496, 2086, 436],
         [
             [2953949, 2564517, 3378678, 3570179, 2523032, 1158131, 391657, 116219, 32858, 9223, 2524, 490],
             [3058924, 3386323, 3624996, 2773724, 1362696, 478646, 143586, 40720, 11323, 3103, 640],
             [3100816, 3600480, 2998994, 1620374, 598262, 183351, 52340, 14614, 3948, 811],
             [3117001, 3198734, 1914806, 761143, 239774, 69377, 19316, 5270, 1076],
             [3121522, 2305980, 974150, 319288, 93708, 26387, 7144, 1464],
         ]),
    26: (16, [(1739768, 1725001), (1829938, 1423538), (2241941, 787699), (1803787, 1317759)],
         [0, 0, 0, 0, 3564686, 2734709, 1360206, 492357, 153029, 45493, 13226, 3760, 1023],
         [
             [2756573, 2512119, 3047359, 3675295, 2945912, 1557164, 585632, 184756, 54767, 15893, 4558, 1212],
             [2990364, 3138828, 3548736, 3151877, 1803923, 709301, 227869, 67931, 19689, 5650, 1533],
             [3087825, 3444380, 3234936, 2082319, 876720, 288810, 86621, 25188, 7152, 1909],
             [3124563, 3268418, 2340083, 1090068, 374248, 113442, 33079, 9454, 2463],
             [3135291, 2649722, 1339534, 490815, 151751, 44407, 12718, 3362],
             [3114563, 1693693, 642268, 205790, 60747, 17430, 4610],
             [2993013, 872303, 279870, 84094, 24222, 6422],
             [2567686, 393572, 116909, 34010, 9041],
             [1662944, 166852, 47937, 12821],
             [734443, 68690, 18241],
             [255114, 26208],
             [78967],
         ]),
}

# Internal split points in thousandths, in addition to the clipping point.
GRID = {
    16: [650, 700, 920, 960],
    17: [650, 880, 920],
    18: [600, 650, 880, 920],
    19: [600, 650, 780, 840, 920, 960],
    20: [590, 875],
    21: [590, 875],
    22: [590, 875],
    23: [590, 875],
    24: [590, 875],
    25: [590, 875],
    26: [565, 850],
}


def score(m, flip):
    """Return a centered Fraction using m calls to flip(label), each ±1."""
    k, pilots, stay, restart = RULES[m]

    def payment(t, balance, pays):
        if not balance:
            return Fraction(0)
        value = pays[(t-abs(balance))//2]
        return Fraction(value if balance > 0 else -value, S)

    balance = 0
    for t in range(1, m+1):
        balance += flip(0)
        left = m-t
        if not balance and t <= 2*len(restart):
            pays = restart[t//2-1]
            return payment(left, sum(flip(1) for _ in range(left)), pays)
        h = t-k
        if 0 <= h < len(pilots) and abs(balance) == k-h:
            a, b = pilots[h]
            fresh = sum(flip(label) for label in range(1, left+1))
            return Fraction(a if balance > 0 else -a, S) + Fraction(b*fresh, S*left)
    return payment(m, balance, stay)


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def counts(m):
    """Remove previously exited prefixes before counting each new event."""
    k, pilots, stay, restart = RULES[m]
    exits = []

    def live(t, j):
        return choose(t, j) - sum(v*choose(t-s, j-u) for s, u, v in exits)

    ties, signals = [], []
    for t in range(1, m):
        if t % 2 == 0 and t <= 2*len(restart):
            v = live(t, t//2)
            ties.append(v)
            exits.append((t, t//2, v))
        h = t-k
        if 0 <= h < len(pilots):
            v = live(t, h)
            signals.append(v)
            exits.extend([(t, h, v), (t, k, v)])
    return ties, signals, [live(m, i) for i in range(len(stay))]


def product(*forms):
    """Coefficient list of the product of linear forms A + B t."""
    coeffs = [1]
    for a, b in forms:
        coeffs = [x*a + y*b for x, y in zip(coeffs + [0], [0] + coeffs)]
    return coeffs


def controls(m, c, lo, hi, mult):
    k, pilots, stay, restart = RULES[m]
    if not (0 <= lo < hi <= 1 and (hi <= c or lo >= c)):
        raise ValueError("Invalid interval")
    tie_counts, pilot_counts, stay_counts = counts(m)
    L = lcm(lo.denominator, hi.denominator)
    u, v = int(lo*L), int(hi*L)
    one, X = (2*L, 2*L), (2*u, 2*v)
    p, q = (L+u, L+v), (L-u, L-v)
    D = one if hi <= c else (X[0]*c.denominator, X[1]*c.denominator)

    def mon(i=0, j=0):
        return product(D, *([one]*(m-i-j)), *([p]*i), *([q]*j))

    den = mon()
    xx = product(D, X, *([one]*(m-1)))
    ww = den if hi <= c else [c.numerator*z for z in product(*([one]*(m+1)))]

    def moments(t, pays, weights):
        mean, second = [0]*(m+2), [0]*(m+2)
        for j, pay in enumerate(pays):
            weight = weights[j]
            plus, minus = mon(t-j, j), mon(j, t-j)
            for i, (aa, bb) in enumerate(zip(plus, minus)):
                mean[i] += weight*pay*(aa-bb)
                second[i] += weight*pay*pay*(aa+bb)
        return mean, second

    f, h = moments(m, stay, stay_counts)
    u, v, t = [0]*(m+2), [0]*(m+2), [0]*(m+2)
    h = [mult*z for z in h]
    for j, (a, b) in enumerate(pilots):
        weight = pilot_counts[j]
        n = m-k-j
        for i, (plus, minus) in enumerate(zip(mon(k, j), mon(j, k))):
            R, Q = weight*(plus-minus), weight*(plus+minus)
            f[i] += a*R
            h[i] += (mult*a*a + (mult//n)*b*b)*Q
            u[i] += b*Q
            v[i] += 2*(mult//n)*(n-1)*b*b*Q
            t[i] += 2*a*b*R

    ties = []
    for j, pays in enumerate(restart, 1):
        n = m-2*j
        r = [tie_counts[j-1]*z for z in mon(j, j)]
        g, o = moments(n, pays, [comb(n, i) for i in range(len(pays))])
        ties.append((r, g, o))

    for i, d in enumerate(den):
        if d <= 0:
            raise ValueError("Nonpositive control denominator")
        row = [d, xx[i], ww[i], mult*S*f[i], h[i], mult*S*u[i], v[i], mult*t[i]]
        for r, g, o in ties:
            row.extend([r[i], mult*S*g[i], mult*o[i]])
        factor = gcd(*row)
        yield tuple(z//factor for z in row)


def vectors(m, mult):
    c = Fraction(isqrt((4*10**12)//(m+1)), 10**6)
    points = sorted({Fraction(0), c, Fraction(1), *(Fraction(x, 1000) for x in GRID[m])})
    rows = {}
    for lo, hi in zip(points, points[1:]):
        for row in controls(m, c, lo, hi, mult):
            rows[row] = None
    return list(rows)


def pair(left, right, mult):
    """Precompute the sign-independent term and parts of the signed term."""
    d, x, w, f, h, _, _, t = left[:8]
    D, X, W, F, H, _, _, T = right[:8]
    base = 2*mult*C*C*w*W - h*D - H*d
    cost = f*D + F*d - (mult//2)*S*S*d*D - t*X - T*x
    rg = 0
    for i in range(8, len(left), 3):
        base -= left[i]*right[i+2] + right[i]*left[i+2]
        rg += left[i]*right[i+1]
    return base, cost, x*D+X*d, x*X, rg


def check(m):
    k, pilots, stay, restart = RULES[m]
    if not (1 <= len(pilots) <= k and 2*len(restart) < m and k+len(pilots) <= m):
        raise ValueError("Invalid pilot schedule")
    if len(stay) != (m+1)//2 or any(len(row) != (m+1)//2-i
                                      for i, row in enumerate(restart, 1)):
        raise ValueError("Invalid payment table")
    mult = 2*lcm(*(m-k-j for j in range(len(pilots))))
    rows = vectors(m, mult)
    size = len(rows)
    table = [[pair(a, b, mult) for b in rows] for a in rows]
    for i, first in enumerate(rows):
        d, _, _, _, _, u, v = first[:7]
        for j in range(i+1):
            D, _, _, _, _, U, V = rows[j][:7]
            base, cost, xd, xx, rg = table[i][j]
            gr = table[j][i][4]
            for z in range(j+1):
                e, _, _, _, _, a, b = rows[z][:7]
                B, P, X, Y, _ = table[j][z]
                A, T, Z, W, _ = table[i][z]
                positive = d*B + D*A + e*base
                p = d*P + u*X - v*Y + rg*e + table[i][z][4]*D
                q = D*T + U*Z - V*W + gr*e + table[j][z][4]*d
                r = e*cost + a*xd - b*xx + table[z][i][4]*D + table[z][j][4]*d
                # The product of the three pairwise signs is positive.
                total = p+q+r
                least = min(total, 2*min(p, q, r)-total)
                if positive+least <= 0:
                    raise ValueError((m, i, j, z))
    print(m, size, comb(size+2, 3), "triples checked", flush=True)


if __name__ == "__main__":
    for m in range(16, 27):
        check(m)
