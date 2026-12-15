import ThresholdHC.Universal.SeriesRectangle

/-!
# Homogeneous basis for the large-depth rectangle

The coordinates satisfy P t = 2 y and B u = 3 X. One common
denominator clears all the products in the truncated series.
-/

noncomputable section
namespace ThresholdHC.Universal.Series.Grid
open Finset

def ip (P y : ℝ) (i : ℕ) := P-2*i*y
def dp (P y : ℝ) (i : ℕ) := P-(2*i+1)*y

def pref (P y X B : ℝ) (low : Bool) (j : ℕ) :=
  (if low then 3*P-y else 3*P) * P^(35-j) * (∏ i ∈ range (2*j), ip P y i) *
    (∏ i ∈ range (35-j), dp P y (j+1+i)) * X^(2*j) * B^(70-2*j)

def den (P y B : ℝ) := 3*P^38*(∏ i ∈ range 36, dp P y i)*B^71

end ThresholdHC.Universal.Series.Grid
end
