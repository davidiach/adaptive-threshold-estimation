"""Recompute the two integer witness tables for the heat product.

This is optional provenance. FiniteFlowCheck and the surrounding soundness
lemmas check the proposed rows entirely in Lean, even if this file is absent.
"""

from fractions import Fraction
from math import ceil, comb, floor
from pathlib import Path

SOURCE = Path(__file__).parent / "ThresholdHC" / "SharpConstants"
SCALE = 10**24
RADIX = 10**27


def witnesses():
    scores = {0: SCALE}
    words, bounds = [], []
    for n in range(1024):
        m = n+1
        if n % 2 == 0:
            scores[0] = m*comb(n, n//2)*SCALE // 2**n
        children = {}
        q = Fraction(n % 2, m+1)
        for s in range(n % 2, m, 2):
            q_next = (2+(m-s)*q)/(m+s+2)
            inside = (1-s*q)/m
            outside = (1-(s+2)*q_next)/m
            if inside <= 0:
                raise ArithmeticError(("missing positive parent", n, s))
            outer_mass = max(outside, 0)
            average = (inside*scores[s] + outer_mass*scores.get(s+2, 0))/(inside+outer_mass)
            children[s+1] = floor(average)
            if outside <= 0:
                break
            q = q_next
        if outside >= 0 or s >= 100 or any(not 0 <= v < RADIX for v in scores.values()):
            raise ArithmeticError(("invalid edge or score", n))
        words.append(str(s + 100*sum(v*RADIX**(j//2) for j, v in scores.items())))
        if n < 400:
            outflow = min(inside, -outside)/2
            hi = Fraction(scores[s]+n, SCALE)
            lo = Fraction(scores[s], SCALE)
            a = ceil(10**18*outflow*(hi**2/4-Fraction(11, 125)*m))
            b = ceil(10**18*outflow*(Fraction(127, 625)*(s+1)-Fraction(12, 25)*lo))
            bounds.append(str((s, a, b)))
        scores = children
    return words + ["0"], bounds + ["(0,0,0)"]


def lookup(values, name, kind):
    """Emit a balanced decision tree with a named subterm every four levels."""
    definitions = []

    def node(lo, hi, depth):
        if hi-lo == 1:
            return values[lo]
        mid = (lo+hi)//2
        left = node(lo, mid, depth+1)
        right = node(mid, hi, depth+1)
        term = f"if n < {mid} then {left} else {right}"
        if depth % 4:
            return f"({term})"
        ident = name if depth == 0 else f"{name}_{lo}_{hi}"
        body = term.replace(" else ", " else\n  ")
        definitions.append(f"def {ident} (n : ℕ) : {kind} :=\n  {body}\n")
        return ident + " n"

    node(0, len(values), 0)
    return "\n".join(definitions)


if __name__ == "__main__":
    words, bounds = witnesses()
    for path, data, name, kind in [
        ("FiniteFlowData.lean", words, "word", "ℕ"),
        ("ResidualData.lean", bounds, "rows", "ℕ × ℤ × ℤ"),
    ]:
        if lookup(data, name, kind) not in (SOURCE / path).read_text(encoding="utf-8"):
            raise ValueError(f"{path} differs from regenerated table")
        print(f"{path} matches all {len(data)-1} rows and the default entry.")
