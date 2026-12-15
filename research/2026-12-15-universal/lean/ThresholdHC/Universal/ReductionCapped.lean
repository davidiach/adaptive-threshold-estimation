import ThresholdHC.Universal.ReductionKernel
import ThresholdHC.Universal.BalanceMoments

/-!
# The hard-budget rule reduced to two scalar comparisons

For each real budget, the rule depends on the integer budget alone.
The outcome distribution integrates the gap and conditional sign law,
while the cap, stopping rule and payments are population independent.
The only additional premise for budgets of at least 51 flips consists
of the scalar inequalities (5) at the scheduled depth.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory Renewal Moments Finset

theorem mixedMass_mean (N : ℕ) (d s a : ℝ) :
    ∑ i, mixedMass N d s i * z N a i = (s - s*bias N d a)/2 := by
  rw [mixedMass_eval, mean_z, mean_z, cost_neg, g_neg, bias]
  ring

theorem mixedMass_second (N : ℕ) (d s a : ℝ) :
    ∑ i, mixedMass N d s i * (z N a i)^2 = second N d a := by
  rw [mixedMass_eval, mean_sq, mean_sq, cost_neg, g_neg, bonus_neg, second]
  ring

theorem mixedMass_weighted (N : ℕ) (d s a : ℝ) :
    ∑ i, mixedMass N d s i * ((z N a i)^2 * c N i / N) = weighted N d a := by
  simp_rw [← mul_div_assoc, ← sum_div]
  rw [mixedMass_eval, mean_sq_c, mean_sq_c, cost_neg, age_neg, g_neg,
    g_neg, bonus_neg, weighted]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (A : Population Ω)
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- At every budget in the large branch, the renewal and conditional-moment
estimates reduce the desired risk bound to (5) on the support of the gap law. -/
theorem capped {m N : ℕ} (hN : 0 < N) (hm : 14*N ≤ m+1) {B : ℝ}
    (hb : 0 < B) (hP : B ≤ m+1)
    (test : ∀ a, Tests m N (A.d a)) :
    retainedRisk (A.law μ hN) (z N (adjust m N)) m (target μ A.s) ≤
      (0.5055 * modulus μ B A.d)^2 := by
  exact family_bound (A.family N) (c N) (c_pos hN) (z N (adjust m N))
    hb hP hm (c_le N) (A.regular μ hN)
    (f := fun a => bias N (A.d a) (adjust m N))
    (C := fun a => cost (2*A.d a) N)
    (v := fun a => second N (A.d a) (adjust m N))
    (v₁ := fun a => weighted N (A.d a) (adjust m N))
    A.hd A.hs A.gap A.sign
    (fun a => mixedMass_cost N (A.d a) (A.s a))
    (fun a => mixedMass_mean N (A.d a) (A.s a) (adjust m N))
    (fun a => mixedMass_second N (A.d a) (A.s a) (adjust m N))
    (fun a => mixedMass_weighted N (A.d a) (A.s a) (adjust m N)) test

/-- Expected squared error at integer budget m, including clipping. -/
def mse (m : ℕ) : ℝ :=
  if hm : 51 ≤ m then
    retainedRisk (A.law μ (show 0 < depth m by have := (depth_bounds hm).1; omega))
      (z (depth m) (adjust m (depth m))) m (target μ A.s)
  else
    fresh (heads μ A.d A.s) m 0 (fun u => (smallPay m u - target μ A.s)^2)

/-- The all-budget conclusion with the pointwise tests as the only
remaining mathematical premise for m ≥ 51. Below 51 no tests are required. -/
theorem guarantee {B : ℝ} (hb : 1 ≤ B)
    (test : 51 ≤ ⌊B⌋₊ → ∀ d ∈ Set.Ioc (0:ℝ) (1/2), Tests ⌊B⌋₊ (depth ⌊B⌋₊) d) :
    Real.sqrt (mse A μ ⌊B⌋₊) ≤ 0.5055 * modulus μ B A.d := by
  have hn : 0 ≤ modulus μ B A.d := integral_nonneg fun a => weight_nonneg (A.gap a).1.le B
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  unfold mse
  split
  next hm =>
    exact capped A μ (by have := (depth_bounds hm).1; omega)
      (depth_bounds hm).2.1 (by linarith) (Nat.lt_floor_add_one B).le
      (fun a => test hm _ (A.gap a))
  next hm =>
    have hu : B < 51 := by
      by_contra! h
      exact hm (Nat.le_floor (by exact_mod_cast h))
    exact small_budget hb hu A.hd A.hs A.gap A.sign

end ThresholdHC.Universal.Reduction
end
