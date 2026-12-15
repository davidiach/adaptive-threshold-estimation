"""Finite power-series calculation of raw walk risk. Floating point only."""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.signal import lfilter

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "2026-12-12-walk"))
from compare import BUDGET, CASES
import risk as original


def moments(p, cap):
    """Cost-indexed tail, probability, centered score and second moment."""
    delta = p-0.5
    g = np.empty(cap+1)
    g[:2] = 1, 0.5
    for i in range(2, cap+1):
        g[i] = ((i-0.5)*g[i-1] - (i-1)*delta**2*g[i-2])/i
    n = np.arange(1, cap+1)
    # First two balance moments on survivors. No survival at the forced cap.
    h = np.r_[0, n*delta*g[:-1]]
    w = np.r_[0, n**2*(g[:-1]-g[1:])]
    last = g[-1]
    g[-1] = h[-1] = w[-1] = 0
    f = np.r_[0, -np.diff(g)]
    u = np.r_[0, 2*delta*g[:-1] - np.diff(h)]/4
    v = np.r_[0, g[:-1] + 4*delta*h[:-1] - np.diff(w)]/16
    expected = [1, delta*g.sum()/2, (3*g.sum()-4*cap*last)/16]
    np.testing.assert_allclose([f.sum(), u.sum(), v.sum()], expected,
                               atol=1e-11, rtol=1e-11)
    return np.array([g, f, u, v])


def calculate(rates, budget, cap, one_item):
    """Extract one coefficient using only causal polynomial division."""
    if cap < 2 or 2*cap > budget:
        raise ValueError("the diagnostic requires 2 <= cap <= budget/2")
    tails, f, u, v = np.mean([one_item(p, cap) for p in rates], axis=0)
    # Integrate f'/(1-f) through order budget to get -log(1-f).
    derivative = np.polynomial.polynomial.polyder(f)
    series = lfilter([1.0], np.r_[1, -f[1:]], np.pad(derivative, (0, budget-cap)))
    log = np.r_[0, series/np.arange(1, budget+1)]
    log[:cap+1] -= f
    # Cancel z^2 before dividing by f^2. The remaining multiplier also
    # starts at z^2, so terms through order budget-2 suffice.
    phi = lfilter([1.0], np.convolve(f[1:], f[1:]), log[2:])
    factor = np.convolve(tails, np.convolve(v, f)-np.convolve(u, u))[2:budget+1]
    variance = float(factor @ phi[::-1][:len(factor)])
    bias = float(u.sum()+0.5) - sum(p > 0.5 for p in rates)/len(rates)
    return bias, math.sqrt(variance), math.sqrt(variance+bias*bias)


if __name__ == "__main__":
    print(f"Raw RMS comparison at {BUDGET} flips")
    print("case              walk    balance    new bias     new SD      bound")
    for name, rates in CASES.items():
        old = calculate(rates, BUDGET, BUDGET//8, original.moments)
        # Compare our finite series division with the earlier Fourier code.
        np.testing.assert_allclose(old[2], original.raw_risk(rates, BUDGET)[2],
                                   rtol=0, atol=1e-9)
        bias, sd, rms = calculate(rates, BUDGET, (BUDGET+10)//15, moments)
        bound = 0.507*np.mean([min(1, 1/(math.sqrt(BUDGET)*abs(p-0.5))) for p in rates])
        if rms > bound:
            raise ArithmeticError(name, rms, bound)
        print(f"{name:12} {old[2]:9.6f} {rms:9.6f} {bias:11.6f} {sd:10.6f} {bound:10.6f}")
