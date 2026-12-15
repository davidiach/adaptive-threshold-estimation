"""Rational end checks for the balance-policy obstruction. Python 3.9+."""

from fractions import Fraction as Q
from math import factorial


def exp_upper(x):
    """Sum through degree 14, then bound the remaining positive terms."""
    if not 0 <= x < 2:
        raise ValueError(x)
    return sum(x**j / factorial(j) for j in range(15)) + x**15 / factorial(15) / (1-x/16)


def certificate(M, root, target):
    H = Q(M, M-16)
    a = H * Q(50,41)
    tau = Q(4,25)
    upper = H * (exp_upper(a*tau) - 1/exp_upper(tau/(1-tau/M))) / (1+a)
    lower = 1/exp_upper(Q(8,5)*H)
    if not (0 < root and root**2 < lower+upper):
        raise ArithmeticError("square root", M)
    bayes = (4-upper/(3+root))/(4*(3+Q(19,20)**2))
    if bayes <= target**2:
        raise ArithmeticError("risk", M)
    print("B >=", M, "coefficient >", target)


if __name__ == "__main__":
    certificate(256, Q(597,1000), Q(5031,10000))
    certificate(4096, Q(604,1000), Q(5033,10000))
