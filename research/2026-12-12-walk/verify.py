"""Exact finite checks for walk.pdf. Standard library only, no input data.

The first two checks are the finite polynomial certificates used in the proof.
The next two are diagnostics of identities on small instances. The last
check verifies the arithmetic of the simultaneous lower bounds.
"""
from fractions import Fraction as Q
from math import comb


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def small_caps():
    """Clear denominators by d=t/(2+2t). Check every coefficient, not a grid."""
    minima = []
    for n in range(1, 13):
        # a[j] = [t^j] (1+t)^n A_n. For survival at i, use
        # (1+2t)^k (1+t)^(n-i-1) t / (2 * 4^i) times binom(i,k)^2.
        a = [Q(0)] * (n + 3)
        for i in range(n):
            for k in range(i + 1):
                for ell in range(k + 1):
                    w = Q(comb(i, k)**2 * comb(k, ell) * 2**ell, 2 * 4**i)
                    for r in range(n - i):
                        a[1 + ell + r] += w * comb(n - 1 - i, r)
        # (1+t)^(n+2) [1+A_n - 6(n+1)d^2(1-A_n)]
        coeffs = []
        for j in range(n + 3):
            c = comb(n + 2, j) + a[j]
            if j >= 1:
                c += 2 * a[j - 1]
            if j >= 2:
                c += a[j - 2] - Q(3 * (n + 1), 2) * (comb(n, j - 2) - a[j - 2])
            require(c >= 0, n, j, c)
            coeffs.append(c)
        minima.append(min(coeffs))
    require(minima == [0, Q(5, 8)] + [1] * 10, minima)
    print("Caps 1 through 12: coefficient minima", *minima)


def large_caps():
    """Check the squared inequality and positivity on the entire half-line."""
    def difference(y):
        v = Q(2, 5) * y
        return 250 * ((1 + 6*y)**2 * v * (Q(3, 2) + v)**2
                      - (6*y - 1)**2 * (1 + v)**3)

    poly = [-250, 2925, -2700, 180, 384]
    # Degree <= 5, so six exact evaluations certify the polynomial identity.
    for y in range(6):
        require(difference(y) == sum(c*y**i for i, c in enumerate(poly)), y)
    for left, right in [(Q(1, 6), 1), (1, 2), (2, None)]:
        # y = (left + right*t)/(1+t), multiply by (1+t)^4.
        # For the last interval y = left + t.
        coeffs = [Q(0)] * 5
        for i, c in enumerate(poly):
            for j in range(i + 1):
                term = c * comb(i, j) * left**(i-j)
                if right is None:
                    coeffs[j] += term
                else:
                    for k in range(5 - i):
                        coeffs[j+k] += term * right**j * comb(4-i, k)
        require(min(coeffs) > 0, left, right, coeffs)
        print(f"Quartic from {left} to {right or 'infinity'}:", *coeffs)


def walk_law():
    """Propagate the actual two branches. Check survival and all cap moments."""
    for p in [Q(0), Q(1, 7), Q(49, 100), Q(1, 2), Q(2, 3), Q(1)]:
        alive = [Q(1)]
        work = mean = second = Q(0)
        for n in range(1, 49):
            work += sum(alive)
            after = []
            at_cap = cap_second = Q(0)
            for k in range(n + 1):
                mass = (p * alive[k - 1] if k else 0) + ((1 - p) * alive[k] if k < n else 0)
                s = 2*k - n
                stop = mass * Q(s*s, n*n + s*s)
                after.append(mass - stop)
                expected = comb(n, k)**2 * p**k * (1-p)**(n-k) / 2**n
                require(after[-1] == expected, p, n, k)
                at_cap += mass * Q(n*s, 2*(n*n+s*s))
                cap_second += mass * Q(n*s, 2*(n*n+s*s))**2
                if s:
                    mean += stop * Q(n, 2*s)
                    second += stop * Q(n, 2*s)**2
            require(at_cap == (p-Q(1, 2))*sum(alive)/2, p, n)
            require(mean == (p-Q(1, 2))*work/2, p, n)
            this_second = (sum(after) - (after[n//2] if n % 2 == 0 else 0))/4
            require(0 <= cap_second <= this_second and second <= work/4, p, n)
            require(sum(after) <= Q(comb(2*n, n), 4**n), p, n)
            alive = after
    print("Walk: six flip laws, every cap through 48, exact survival and moments")


def completed_calls():
    """Enumerate correlated (cost, score) pairs, including the overshoot."""
    for calls in [((1, -3, Q(1, 4)), (2, 2, Q(3, 4))),
                  ((1, 1, Q(1, 3)), (2, -2, Q(1, 2)), (4, 7, Q(1, 6)))]:
        mu = sum(p*z for _, z, p in calls)
        var = sum(p*(z-mu)**2 for _, z, p in calls)
        c = sum(p*w for w, _, p in calls)
        cap = max(w for w, _, _ in calls)
        for budget in range(2*cap + 1, 14):
            mass = mean = mse = estimated = Q(0)

            def visit(left, prob, k, total, squares):
                nonlocal mass, mean, mse, estimated
                for cost, z, p in calls:
                    weight = prob*p
                    if cost <= left:
                        visit(left-cost, weight, k+1, total+z, squares+z*z)
                    else:
                        mass += weight
                        mean += weight*total/k
                        mse += weight*(Q(total, k)-mu)**2
                        estimated += weight*(squares-Q(total*total, k))/(k*(k-1))

            visit(budget, Q(1), 0, 0, 0)
            require(mass == 1 and mean == mu and mse == estimated, calls, budget)
            require(mse <= c*var/(budget-2*cap), calls, budget)
    print("Completed calls: exact mean, variance identity and bound through budget 13")


def blind_lower():
    """Page 7. Check both strict decimals without a floating-point root."""
    eta = Q(7, 32768)
    for t in range(1, 18):
        require((120-7*t)*2**t <= 32768*t, t)
    require((1 + 16*eta/15) / (4*(1+eta)) > Q("0.50000355")**2, "expected")
    c = Q("0.500521")
    # (1/2 - 2c/sqrt(6))^2 > 16(c^2 - 1/4).
    require(4*c*c < Q(6, 4), "positive part")
    lhs = Q(1, 4) + 2*c*c/3 - 16*(c*c - Q(1, 4))
    require(lhs > 0 and lhs**2 > 2*c*c/3, "hard")
    print("Blind lower bounds: integer envelope and both strict decimals")


if __name__ == "__main__":
    small_caps()
    large_caps()
    walk_law()
    completed_calls()
    blind_lower()
