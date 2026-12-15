"""Exact adaptive Bayes recursion and rational separation checks for balance.pdf."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod


def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)


def bayes(flips, rare, small, large):
    """Minimum squared loss for a fair prior on all-plus and all-minus signs.

    Each entry (n,k) records one coin with k heads in n flips. Recursion
    integrates *unnormalized* losses against the reference fair tape.
    """
    @lru_cache(None)
    def density(n, k):
        def likelihood(gap):
            return (1+2*gap)**k * (1-2*gap)**(n-k)
        return (1-rare)*likelihood(small) + rare*likelihood(large)

    @lru_cache(None)
    def value(state, left):
        if not left:
            a = prod((density(n, k) for n, k in state), start=Q(1))
            b = prod((density(n, n-k) for n, k in state), start=Q(1))
            return a*b/(2*(a+b))

        def choose(i, n, k):
            rest = state[:i] + state[i+1:]

            def after(bit):
                return value(tuple(sorted(rest + ((n+1, k+bit),))), left-1)

            return (after(0)+after(1))/2

        return min(choose(i, n, k) for i, (n, k) in enumerate(state+((0, 0),))
                   if i == 0 or state[i-1] != (n, k))

    return value((), flips)


def finite():
    root = Q(2449489, 10**6)
    small, large, rare = Q(1, 10**8), Q(1, 2), Q(3, 250)
    check(5 < root**2 < 6 and root*small < 1 < root*large, "scales")
    check(bayes(1, rare, small, large) == Q(1, 4)-((1-rare)*small+rare*large)**2,
          "one flip")
    check(bayes(5, 0, small, large) == bayes(5, 1, large, small), "single gap")
    omega = 1-rare+rare/(root*large)
    mse = bayes(5, rare, small, large)
    check(mse > (Q(500513, 10**6)*omega)**2, "adaptive Bayes bound")
    print("Five flips, known law: optimal Bayes RMS / omega =", float(mse)**0.5/float(omega))


def small_budget():
    budget, e, tiny, n = Q(399, 100), Q(3, 25), Q(1, 10**8), 11
    hard = bayes(3, e, tiny, Q(1, 2))
    eta = (1-e)*(Q(1, 2**(n-1))+n*tiny)
    soft = ((1-e+eta)**2+e+eta)/4
    check((1-e)*(3+n*n*tiny)+e*n < budget < 4, "mean work")
    check(hard > Q(48767, 100000)**2 and soft < Q(47350, 100000)**2,
          "three flips")
    check(hard > Q(1029, 1000)**2*soft, "relative separation")
    print("B = 3.99: hard RMS > 1.029 times expected-budget RMS")
    # Repeat at an integer budget, so neither conclusion depends on rounding.
    e, n = Q(2, 25), 15
    hard = bayes(4, e, tiny, Q(1, 2))
    eta = (1-e)*(Q(1, 2**(n-1))+n*tiny)
    soft = ((1-e+eta)**2+e+eta)/4
    check((1-e)*(3+n*n*tiny)+e*n < 4, "integer mean work")
    check(hard > Q(1017, 1000)**2*soft, "integer relative separation")
    print("B = 4: hard RMS > 1.017 times expected-budget RMS")


def exp_lower(x):
    return sum(x**j/factorial(j) for j in range(50))


def separation():
    e, tol = Q(1, 20000), Q(1, 10**12)
    omega = 1-e/9
    x = Q(9, 8)
    exponent = Q(6, 5)*4*x*x
    # Terms after the first omitted one decrease at least geometrically.
    check(exp_lower(exponent) + exponent**50/factorial(50)/(1-exponent/51) < 450,
          "second moments")
    hard = (1-2250*e**2/(1-e)**2)/4-tol
    check(hard > (Q(500001, 10**6)*omega)**2, "uniform hard lower")

    threshold = 10**7
    check(4*x*x/6 < Q(92, 100)**2 and exp_lower(Q(4)) > 24, "log odds")
    check(4*tol < 2*x*x/1000, "tiny drift")
    check(exp_lower(Q(161, 100)) > 5 and exp_lower(Q(17)) > 2*threshold,
          "log overshoots")
    check((Q(161, 100)/(2*x*x)+Q(2, 6))/Q(999, 1000) < Q(98, 100),
          "short work")
    check(17/(2*x*x) < 7 and Q(98, 100)+7*e < 1, "long work")
    eta = Q(1, threshold)+tol
    soft = (1-Q(3, 10)*e+3*eta+(e/2+eta)**2)/4
    check(soft < omega**2/4, "expected upper")
    print("Every real B >= 6: hard > 0.500001 omega and expected < 0.5 omega")


if __name__ == "__main__":
    finite()
    small_budget()
    separation()
