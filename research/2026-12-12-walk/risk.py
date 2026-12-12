"""Numerical raw RMS via renewal generating functions, independent of walk.py.

This is a research diagnostic for the six finite examples, not interval
arithmetic. See README.md for the coefficient formula and aliasing bound.
"""
import math

import numpy as np
from scipy.stats import binom

from compare import BUDGET, CASES


def moments(p, cap):
    """Polynomials for the tails, cost, score and squared score of one call."""
    delta = p - 0.5
    gap2 = delta**2
    g = np.empty(cap + 1)
    g[:2] = 1.0, 0.5
    ties = np.zeros_like(g)
    tie = 1.0
    for n in range(2, cap + 1):
        g[n] = ((n-0.5)*g[n-1] - (n-1)*gap2*g[n-2]) / n
        if n % 2 == 0:
            tie *= ((n-1)/n)**2 * (1-4*gap2)
            ties[n] = tie

    cost = np.zeros_like(g)
    cost[1:] = g[:-1] - g[1:]
    cost[-1] = g[-2]  # terminal call stops for sure
    score = np.zeros_like(g)
    score[1:] = delta*g[:-1]/2
    square = (g-ties)/4
    square[0] = 0
    k = np.arange(cap+1, dtype=float)
    s2 = (2*k-cap)**2
    mass = binom.pmf(k, cap, p) * binom.pmf(k, cap, 0.5)
    square[-1] = sum(mass * s2 / (cap**2 + s2)) / 4
    g[-1] = 0  # P(C > cap) = 0
    return np.array([g, cost, score, square])


def raw_risk(rates, budget, damping=4.0):
    """Return bias, sampling variance and RMS for a uniform list of rates."""
    if budget < 8:
        raise ValueError("the diagnostic uses integer budgets at least eight")
    cap = budget // 8
    coeffs = np.mean([moments(p, cap) for p in rates], axis=0)
    # Pad to at least eight budget lengths, evaluate on a circle inside 1.
    size = 1 << (8*budget-1).bit_length()
    weights = np.exp(-damping * np.arange(cap+1) / budget)
    tails, f, u, v = np.fft.rfft(coeffs*weights, n=size)
    phi = np.empty_like(f)
    small = np.abs(f) < 0.01
    phi[small] = np.polynomial.polynomial.polyval(f[small], [1/k for k in range(2, 12)])
    z = f[~small]
    phi[~small] = (-np.log1p(-z)-z) / z**2
    values = np.fft.irfft(tails * (v*f-u*u) * phi, n=size)
    variance = float(values[budget]) * math.exp(damping)
    truth = sum(p > 0.5 for p in rates) / len(rates)
    bias = float(coeffs[2].sum()) + 0.5 - truth
    return bias, variance, math.sqrt(variance + bias*bias)


def check_two_flip_cap():
    # Independent calculation at p=3/4. The cost is a uniform draw on {1,2}.
    # Conditional on cost 1, Z is +/-1/2. At cost 2, Z is +/-1/4 or zero.
    for budget in range(16, 24):
        mse = 0
        for count in range(8, budget+1):
            for twos in range(count+1):
                left = budget-count-twos
                if left not in (0, 1):
                    continue
                weight = math.comb(count, twos) / 2**(count+left)
                ones = count-twos
                mean = (ones/4 + twos/8) / count
                var = (3*ones/16 + 3*twos/128) / count**2
                mse += weight*(var+(mean-0.5)**2)
        rms = raw_risk([0.75], budget)[2]
        if abs(rms*rms - mse) > 1e-12:
            raise ArithmeticError("two-flip cap cross-check", budget, rms, mse)


if __name__ == "__main__":
    check_two_flip_cap()
    print(f"Raw walk at {BUDGET} flips")
    print("case              bias        SD       RMS")
    for name, rates in CASES.items():
        bias, variance, rms = raw_risk(rates, BUDGET)
        check = raw_risk(rates, BUDGET, 5.0)
        if abs(check[2]-rms) > 1e-9:
            raise ArithmeticError("sensitivity to contour radius")
        print(f"{name:12} {bias:9.6f} {math.sqrt(variance):9.6f} {rms:9.6f}")
