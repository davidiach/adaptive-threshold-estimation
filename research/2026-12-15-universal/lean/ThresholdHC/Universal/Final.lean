import ThresholdHC.Universal.ReductionCapped
import ThresholdHC.Universal.Sequential
import ThresholdHC.Universal.FiniteClose
import ThresholdHC.Universal.FiniteCheck0
import ThresholdHC.Universal.FiniteCheck1
import ThresholdHC.Universal.FiniteCheck2
import ThresholdHC.Universal.FiniteCheck3
import ThresholdHC.Universal.FiniteCheck4
import ThresholdHC.Universal.SeriesLarge
import ThresholdHC.Universal.GridAll

/-!
# An unconditional hard-budget upper bound for the rule in AGE.md

The first 1,092 budgets of the capped branch have individual polynomial
certificates. At depth 72 the uniform proof takes over.
-/

namespace ThresholdHC.Universal
open MeasureTheory Reduction

theorem finite_budgets : Finite.Valid 51 1143 := by
  exact Finite.chain Finite.checked0 (Finite.chain Finite.checked1
    (Finite.chain Finite.checked2 (Finite.chain Finite.checked3 Finite.checked4)))

theorem all_tests {m : ℕ} (hm : 51 ≤ m) (d : ℝ) (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) :
    Tests m (depth m) d := by
  by_cases hn : 72 ≤ depth m
  · exact Series.large_tests (Series.Grid.rectangle_of_checks Series.Grid.all_checks) rfl hn hd
  · have hu : m < 1143 := by unfold depth at hn; omega
    exact Finite.checked_budget hm (finite_budgets m hm hu) d hd

/-- RMS error of the specified population-independent rule, including clipping. -/
theorem age_bound {Ω : Type*} [MeasurableSpace Ω] (A : Population Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B : ℝ} (hb : 1 ≤ B) :
    Real.sqrt (mse A μ ⌊B⌋₊) ≤ 0.5055 * modulus μ B A.d :=
  guarantee A μ hb (fun hm => all_tests hm)

/-- At the call level the risk uses the sequentially retained prefix.
This equality includes the average, the shift by one half and clipping. -/
theorem retained_formula {α : Type} [Fintype α] (P : Renewal.Law α) (z : α → ℝ)
    (m : ℕ) (θ : ℝ) :
    retainedRisk P z m θ =
      P.draw (m+1) (fun xs =>
        let r := P.retain z m xs
        (clip (1/2+r.2.2/r.1)-θ)^2) :=
  P.completed_eq_retain z (Nat.lt_succ_self m) (fun n u => (clip (1/2+u.2/n)-θ)^2)

end ThresholdHC.Universal
