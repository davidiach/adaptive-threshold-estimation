"""Run the standard-library arithmetic and short-path checks for this package."""
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def derivative_bounds(y):
    """Consecutive alternating sums bounding 1 - y phi(y)."""
    require(0 < y <= Q(7, 5), "series domain")
    term = -y*y
    total = 1+term
    for j in range(1, 24):
        term *= -y*y/(2*j+1)
        total += term
    return total-term, total


def constants():
    lo, hi = Q("1.30692972771928"), Q("1.30692972771929")
    require(derivative_bounds(lo)[0] > 0 > derivative_bounds(hi)[1], "root")
    require(Q(".32673243") < lo/4 < hi/4 < Q(".32673244"), "RMS")
    require(Q(".10675408") < lo**2/16 < hi**2/16 < Q(".10675409"), "product")
    require(Q(".43064") < 1-hi**2/3 < 1-lo**2/3 < Q(".43065"), "work")
    print("Root and limiting constants enclosed. 43.064% < flip saving < 43.065%.",
          flush=True)


def adaptation():
    x, b, slope = Q(4, 5), Q(17, 100), Q(7, 50)
    for s, expected in ((-1, Q(215758805, 226934784)), (0, Q(15062161, 15704064)),
                        (1, Q(48703205, 44413710336))):
        m = (b+s*x)/(1+s*b*x)
        derivative = x*(1-m*m)/(1-b*b)-slope*(m+x*s*(1-m*m)/(1-x*x))
        require(derivative**2/(x*x*(1-x*x*m*m)) == expected < Q(24, 25), s)
    hi, lo, a = Q(".81"), Q(".79"), Q(".18")
    bound = hi*Q(3, 32)/(1-a*a)+slope*(1+hi*Q(3, 16)/(1-hi*hi))
    require(bound < Q(".281") and lo**2*(1-hi**2) > Q(".214"), "tail")
    require(Q(".281")**2/Q(".214") < Q(".4"), "tail ratio")
    print("Unknown-gap information comparisons passed.", flush=True)


if __name__ == "__main__":
    constants()
    adaptation()
    root = Path(__file__).resolve().parent
    for name in ("premium.py", "heat/heat.py", "heat/sampler.py", "heat/estimate.py",
                 "third-score/verify.py", "five-flips/verify.py", "sparse/check_complete.py"):
        subprocess.run([sys.executable, *(["-O"] * sys.flags.optimize), str(root/name)],
                       check=True, cwd=root)
