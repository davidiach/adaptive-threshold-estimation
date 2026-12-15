"""Raw RMS from renewal series, plus an independent small-budget enumeration.

Run from this directory. The six cases and power series routines are from the
public December 12 research notes. Numerical diagnostics, not certificates.
"""
from functools import lru_cache
from itertools import islice
from math import exp, lgamma, log, sqrt
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "heat"))
from estimate import boundaries
sys.path.insert(0, str(HERE.parent / "2026-12-12-balance"))
# The earlier module imports 'compare' from the December 12 walk directory.
from raw_risk import BUDGET, CASES, calculate as renewal, moments as balance_moments


@lru_cache(maxsize=2)
def table(cap):
    edges = list(islice(boundaries(), cap))
    return (np.arange(1, cap+1), np.array([e.balance for e in edges]),
            np.array([e.fair_exit for e in edges]), np.array([e.score for e in edges]))


def moments(p, cap):
    n, s, exit_mass, score = table(cap)
    # Tilt each pair of symmetric fair exits to a fixed drift.
    if p == 0 or p == 1:
        hi = np.zeros_like(exit_mass)
        unanimous = (n == s) & (exit_mass > 0)
        hi[unanimous] = np.exp2(n[unanimous])
        lo = np.zeros_like(hi)
        if p == 0:
            hi, lo = lo, hi
    else:
        def likelihood(sign):
            return np.exp((n+sign*s)*np.log(2*p)/2 + (n-sign*s)*np.log(2-2*p)/2)
        hi, lo = likelihood(1), likelihood(-1)
    f = np.r_[0., exit_mass*(hi+lo)]
    u = np.r_[0., exit_mass*(hi-lo)*score]
    v = np.r_[0., f[1:]*score**2]
    # The remaining probability at the item cap scores zero.
    f[-1] += 1-f.sum()
    if f.min() < -1e-11:
        raise ArithmeticError(("negative mass", f.min()))
    tails = 1-np.cumsum(f)
    tails[-1] = 0.
    return np.array([tails, f, u, v])


def calculate(rates, budget, cap, kernel):
    """Cross-check causal division against a damped contour as in the walk note."""
    answer = renewal(rates, budget, cap, kernel)
    coeffs = np.mean([kernel(p, cap) for p in rates], axis=0)
    size = 1 << (8*budget-1).bit_length()
    weights = np.exp(-5*np.arange(cap+1)/budget)
    tails, f, u, v = np.fft.rfft(coeffs*weights, n=size)
    phi = np.empty_like(f)
    small = np.abs(f) < .01
    phi[small] = np.polynomial.polynomial.polyval(f[small], [1/k for k in range(2, 12)])
    z = f[~small]
    phi[~small] = (-np.log1p(-z)-z)/z**2
    variance = np.fft.irfft(tails*(v*f-u*u)*phi, n=size)[budget]*exp(5)
    np.testing.assert_allclose(answer[1]**2, variance, atol=1e-10, rtol=0)
    return answer


def cross_check():
    """Enumerate all complete and partial calls on a 12-flip tape."""
    from sampler import rows
    b = 12
    rates = [.2, .75]
    outcomes = []

    def step(p, n, s, prob):
        for bit, freq in ((-1, 1-p), (1, p)):
            nxt = s+bit
            row = states[n-1][abs(nxt)]
            run = float(row.continuation)
            if run < 1:
                outcomes.append((prob*freq*(1-run), n, np.sign(nxt)*float(row.ratio)/2))
            if run and n < b//4:
                step(p, n+1, nxt, prob*freq*run)
            elif run:
                outcomes.append((prob*freq*run, n, 0.))

    states = list(islice(rows(), b//4))
    for p in rates:
        step(p, 1, 0, 1/len(rates))
    # Aggregate first and second moments of the sum by cost and item count.
    live = {(0, 0): np.array([1., 0., 0.])}
    expected = 0.
    while live:
        following = {}
        for (used, count), (mass, a, a2) in live.items():
            for prob, cost, z in outcomes:
                if cost+used > b:
                    expected += prob*a2/count**2
                else:
                    key = (used+cost, count+1)
                    following[key] = following.get(key, 0) + prob*np.array(
                        [mass, a+mass*z, a2+2*a*z+mass*z*z])
        live = following
    mse = calculate(rates, b, b//4, moments)[2]**2
    np.testing.assert_allclose(mse, expected, atol=1e-13, rtol=0)


def uniform_heat(unused, cap):
    # Uniform p gives mass 1/((n+1) binom(n,k)) to an ordered word.
    n, s, exits, score = table(cap)
    tilt = np.array([exp(i*log(2)+lgamma((i+j)//2+1)+lgamma((i-j)//2+1)-lgamma(i+2))
                     for i, j in zip(n, s)])
    f = np.r_[0., 2*exits*tilt]
    v = np.r_[0., f[1:]*score**2]
    f[-1] += 1-f.sum()
    tails = 1-np.cumsum(f)
    tails[-1] = 0.
    return np.array([tails, f, np.zeros_like(f), v])


def uniform_balance(unused, cap):
    # Integrating the fair-binomial survivor weights over p yields
    # a fair Binomial(n, 1/2) count distribution of total mass 1/(n+1).
    n = np.arange(1, cap+1)
    g = 1/np.arange(1, cap+2)
    stopped = (3*np.cumsum(g[:-1])-5*n*g[1:])/16
    stopped[-1] += cap*g[-1]/16  # balance also pays survivors at the cap
    g[-1] = 0
    return np.array([g, np.r_[0., -np.diff(g)], np.zeros_like(g),
                     np.r_[0., np.diff(stopped, prepend=0.)]])


def uniform_check():
    # The Gauss rule integrates polynomials of degree <= 35 exactly in theory.
    nodes, weights = np.polynomial.legendre.leggauss(18)
    for formula, fixed in [(uniform_balance, balance_moments), (uniform_heat, moments)]:
        check = sum(w*fixed((u+1)/2, 32)/2 for u, w in zip(nodes, weights))
        np.testing.assert_allclose(check, formula(None, 32), rtol=0, atol=1e-12)


if __name__ == "__main__":
    cross_check()
    print(f"Raw RMS for {BUDGET} flips. Both estimators use the same public cases.")
    print("case          balance      heat    heat bias   heat SD")
    for name, rates in CASES.items():
        older = calculate(rates, BUDGET, (BUDGET+10)//15, balance_moments)
        bias, sd, rms = calculate(rates, BUDGET, BUDGET//4, moments)
        print(f"{name:12} {older[2]:9.6f} {rms:9.6f} {bias:11.6f} {sd:9.6f}")

    uniform_check()
    print("Uniform heads probability, fair signs. Raw RMS and ratio to omega.")
    # calculate() expects a list of rates to set the true fraction. These
    # placeholders give target 1/2. Each kernel already integrated over p.
    for b in (256, 1024, 4096, 16384, 32768):
        omega = (2+log(b/4))/sqrt(b)
        prev = calculate([0, 1], b, (b+10)//15, uniform_balance)[2]
        new = calculate([0, 1], b, b//4, uniform_heat)[2]
        print(f"{b:6}  {prev:.6f}  {new:.6f}  {prev/omega:.5f}  {new/omega:.5f}")
