import ThresholdHC.Universal.GridCodes

/-!
# Real sign tests for one homogeneous coordinate chart
-/

namespace ThresholdHC.Universal.Series.Grid
open Finset

def Positive (l h q : ℕ) (x y : ℝ) (hi low last : Bool) : Prop :=
  let P := 144*(1+y)
  let B := (q:ℝ)*(1+x)
  let X := (l:ℝ)+h*x
  let S := den P y B
  let F := S + ∑ j ∈ range (count last), biasTerm P y X B (kval hi) low j
  let V := ∑ j ∈ range 36, widthTerm P y X B (kval hi) low j
  let p : ℝ := pnum hi
  0 ≤ (4*1011^2*p)*S^2 - 2000^2 * (p*F^2+36*V^2) ∧
  0 ≤ (4*1011^2*p*(288-p))*S^2*B^2 - 2000^2*9*2304*(p*F^2+36*V^2)*X^2

end ThresholdHC.Universal.Series.Grid
