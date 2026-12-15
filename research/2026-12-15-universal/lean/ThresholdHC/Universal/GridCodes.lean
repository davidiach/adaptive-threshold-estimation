import ThresholdHC.Universal.GridBasis
import ThresholdHC.Universal.GridDefs
import ThresholdHC.Universal.GridScale

/-!
# Packed bias and width comparisons

The common integer C clears the rational coefficients. The square
of the bias contributes degree 142 in x and 148 in y. The second
test adds two to the x degree. Thus a stride of 145 suffices.
-/

namespace ThresholdHC.Universal.Series.Grid
open PackedGrid

def bits : ℕ := 2660
def stride : ℕ := 145

def signedC (v : ℤ) := lit v.toNat - lit (-v).toNat

def pnum (hi : Bool) : ℕ := if hi then 145 else 143
def count (last : Bool) : ℕ := if last then 36 else 35

def both (p : ℕ) (X B S F V : Code) : Bool :=
  let L := lit p * (F*F) + lit 36 * (V*V)
  test bits stride (lit (4*1011^2*p)*(S*S) - lit (2000^2)*L) &&
  test bits stride (lit (4*1011^2*p*(288-p))*(S*S)*(B*B) - lit (2000^2*9*2304)*L*(X*X))

end ThresholdHC.Universal.Series.Grid
