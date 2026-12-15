"""Finite exact checks for the sparse-magnitude note (standard library).

The two Bellman recursions optimize over fresh flips, live runs of any
available length and mixed coins, without a greedy restriction. Additional
checks cover the smooth dual inequality and a critical-window coefficient.
These checks do not certify the asymptotic statements.
"""

from fractions import Fraction as Q
from functools import lru_cache


def check(condition: bool, context: object) -> None:
    if not condition:
        raise ArithmeticError(context)


def value(m: int) -> Q:
    return Q(12, 5) * (2**m - 1) + Q(16, 15) * (1 - Q(-1, 2) ** m)


def outcomes(state: tuple[int, ...]):
    """All distinct pairs of run-length states after a changed or matching bit."""
    for i, n in enumerate(state):
        if i and state[i - 1] == n:
            continue
        dead = state[:i] + state[i + 1 :]
        live = tuple(sorted(dead + (n + 1,)))
        yield n, dead, live


@lru_cache(maxsize=None)
def best(steps: int, state: tuple[int, ...]) -> Q:
    """Maximum expected future sum of increment variances in Section 1."""
    if steps == 0:
        return Q(0)
    options = [
        best(steps - 1, state),
        4 + best(steps - 1, (1,) + state),
    ]
    for n, dead, live in outcomes(state):
        options.append(4**n + (best(steps - 1, dead) + best(steps - 1, live)) / 2)
    return max(options)


@lru_cache(maxsize=None)
def hit(k: int, steps: int, state: tuple[int, ...]) -> Q:
    """Best probability of k unanimous bits on any label by the deadline."""
    if state and state[-1] >= k:
        return Q(1)
    if steps == 0:
        return Q(0)
    options = [
        hit(k, steps - 1, state),
        hit(k, steps - 1, (1,) + state),
    ]
    for _, dead, live in outcomes(state):
        options.append((hit(k, steps - 1, dead) + hit(k, steps - 1, live)) / 2)
    return max(options)


def renewal(j: int) -> Q:
    return (1 + 2 * Q(-1, 2) ** j) / 3


def check_dual() -> None:
    """Check the smooth inequality at rational slopes, including both signs."""
    for k in range(2, 20):
        c = 3 - Q(2) ** (2 - k)
        check(c == 1 + 2 * sum(Q(2) ** (-n) for n in range(1, k)), k)
        for j in range(-100, 101):
            x = Q(j, 100)
            derivative = c * x / (1 + 3 * x**2)
            check(abs(derivative) <= 1, (k, x))
            for sign in (-1, 1):
                loss = (1 - x**2) * (1 + sign * x)
                upper = 1 + sign * derivative / c
                check(loss <= upper, (k, x, sign))


def main() -> None:
    for m in range(21):
        check(value(m) == best(m, ()), m)
    print("Fair-tape Bellman values agree for m = 0,...,20.")
    print("V_12/4 =", value(12) / 4)

    check_dual()
    print("Smooth dual tests passed for k = 2,...,19 at 201 rational slopes.")

    for k in range(2, 13):
        for m in range(k, 2 * k):
            priority = sum(renewal(j) for j in range(m - k + 1)) * Q(2) ** (1 - k)
            check(hit(k, m, ()) == priority, (k, m))
        hit.cache_clear()
    print("Priority hit probabilities agree for k = 2,...,12 and k <= m < 2k.")

    # For z = 1, the terms after j = n-1 total at most 2^(-n).
    n = 48
    lower = sum(renewal(j) / (2 ** (j + 1) + 1) for j in range(n))
    upper = lower + Q(2) ** (-n)
    digits = 12
    a = int(lower * 10**digits)
    check(int(upper * 10**digits) == a, (lower, upper))
    print(f"0.{a:012d} < J(1) < 0.{a + 1:012d}")


if __name__ == "__main__":
    main()
