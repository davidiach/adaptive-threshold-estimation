"""Exact finite checks for the two-gap example in example.md."""

from fractions import Fraction as F


def check(condition: bool, statement: str) -> None:
    if not condition:
        raise ArithmeticError(statement)


def main() -> None:
    p, q = F(4, 5), F(1, 5)
    x = p - q
    b = p * q
    w = 1 - b

    def posterior(k: int) -> F:
        return (p**k - q**k) / (p**k + q**k)

    def weight(n: int) -> F:
        return 1 + p**n + q**n

    m = posterior(2)
    extra = 2 / (p**2 + q**2)
    check(x == F(3, 5) and m == F(15, 17), "drift and posterior")
    check(extra == 2 * m / x == F(50, 17), "mean duration after a tie")
    j = b * m**2 / (2 + b * extra - 1 / w)
    check(j == F(756, 7769), "information per flip")
    check(j / w + b * m**2 == j * (2 + b * extra), "tree B tie")

    v0 = m**2 - j * extra
    v1 = v0 + j
    check(v0 == F(225, 457) > 0, "mixed state zero")
    check(v1 == F(4581, 7769) > x**2, "mixed state one")
    u1 = (1 + x * posterior(1)) / 2
    check(u1 * m**2 + (1 - u1) * v0 - j == v1, "continue at one")
    u2 = (1 + x * m) / 2
    slack = m**2 + j - u2 * posterior(3) ** 2 - (1 - u2) * v1
    check(slack == F(804564, 42923725) > 0, "stop at two")
    y = posterior(3) ** 2
    check(x**2 * (1 - y) ** 2 / (1 - x**2 * y) < j, "stop at three")

    # Enclose r = sqrt(j). All comparisons below use rational endpoints.
    lo, hi = F("0.31194522128"), F("0.31194522129")
    check(0 < lo < hi and lo**2 < j < hi**2, "square root enclosure")
    check(0 < 2 * lo - x < 2 * hi - x < 1, "direction at the large gap")
    check(weight(2) / weight(1) == w, "agreement probability")
    check(1 - weight(3) / weight(2) == F(2, 21) < j, "next mismatch")
    check(j / w + b * v0 - j == j, "continue after one head")
    for r in (lo, hi):
        z = 2 * r - x
        score2 = (p**2 - q**2 + z) / weight(2)
        score3 = (p**3 - q**3 + z) / weight(3)
        check(score2 == r / w and 0 < score3 < score2, "third head")
        a = (1 - x) * r
        c = 2 * b * m**2 - (1 - x) * score2
        check(a > 0 and c > 0, "positive mixing weights")

    inverse = (2 / x + 2) / 2
    check(inverse == F(8, 3), "inverse gap moment")
    lower = (lo + (1 - x) / 2) ** 2 / (4 * j)
    upper = (hi + (1 - x) / 2) ** 2 / (4 * j)
    check(F("0.6733336539") < lower < upper < F("0.6733336541"), "constant")
    benchmark = inverse**2 / 16
    check(F("1.5150007") * benchmark < lower, "lower ratio")
    check(upper < F("1.5150008") * benchmark, "upper ratio")
    print("Two-gap checks passed. 1.5150007 < 16 C_mu / I^2 < 1.5150008")


if __name__ == "__main__":
    main()
