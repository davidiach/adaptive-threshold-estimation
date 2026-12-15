import ThresholdHC.Universal.GridFastProof
import ThresholdHC.Universal.GridTerms
import ThresholdHC.Universal.GridCharts

/-!
# From real chart tests to the continuous rectangle

The positive common denominator clears both truncated coordinates.
Three charts cover the rectangle, each with two budget ratios, two
Wallis endpoints and two truncations of the bias.
-/

namespace ThresholdHC.Universal.Series.Grid
open Finset

def Checks : Prop :=
  ∀ l h q : ℕ, (l=0 ∧ h=1 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=2) →
    ∀ hi low last : Bool, checkFast l h q hi low last = true

private theorem kval_eq (hi : Bool) : (pnum hi:ℝ)/9 = kval hi := by
  cases hi <;> norm_num [pnum, kval]

theorem charts_of_positive
    (checked : ∀ l h q : ℕ, (l=0 ∧ h=1 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=2) →
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ hi low last : Bool, Positive l h q x y hi low last) :
    Charts := by
  intro l h q hs x y hx hy hi low last
  let P := 144*(1+y)
  let t := 2*y/P
  let B := (q:ℝ)*(1+x)
  let X := (l:ℝ)+h*x
  let u := 3*X/B
  let k := kval hi
  let n := count last
  let H := Hval low*(if low then 1-t/6 else 1)
  have hP : 0 < P := by unfold P; positivity
  have hq : (0:ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have hb : 0 < B := by unfold B; positivity
  have ht : t ∈ Set.Icc (0:ℝ) (1/72) := by
    unfold t
    refine ⟨by positivity, (div_le_iff₀ hP).mpr ?_⟩
    unfold P
    linarith
  have he : P*t = 2*y := mul_div_cancel₀ _ hP.ne'
  have hu : B*u = 3*X := mul_div_cancel₀ _ hb.ne'
  have hp : (0:ℝ) < pnum hi := by cases hi <;> norm_num [pnum]
  have hS := den_pos ht hP hb he
  have hn : n ≤ 36 := by unfold n count; split <;> decide
  have ha := checked l h q hs x y hx hy hi low last
  let F := den P y B + ∑ j ∈ range n, biasTerm P y X B k low j
  let V := ∑ j ∈ range 36, widthTerm P y X B k low j
  have hh := safe_of_signs (pnum hi) X B (den P y B) F V hp hb hS ha.1 ha.2
  have hF : F / den P y B = truncatedBias t u k H n := by
    rw [div_eq_iff hS.ne', mul_comm]
    exact bias_eq ht hP hb he hu k low hn
  have hV : V / den P y B = truncatedWidth t u k H := by
    rw [div_eq_iff hS.ne', mul_comm]
    exact width_eq ht hP hb he hu k low
  rw [hF, hV, kval_eq] at hh
  exact hh

/-- The 24 integer predicates suffice for every point of the rectangle. -/
theorem rectangle_of_checks (checks : Checks) : Rectangle := by
  apply rectangle_of_charts
  apply charts_of_positive
  intro l h q hs x y hx hy hi low last
  exact rep_checkFast l h q hx hy hi low last (checks l h q hs hi low last)

end ThresholdHC.Universal.Series.Grid
