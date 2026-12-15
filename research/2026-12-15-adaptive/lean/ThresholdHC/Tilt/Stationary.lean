import ThresholdHC.Tilt.Mixture
import ThresholdHC.Tilt.FlowTotals

/-!
# Stationary age for the actual stopping lottery

The probability space can encode any distribution of biases, including
the fair and deterministic endpoints. Each survival probability is the
sum of the masses from the forward recursion through that stopping draw.
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

theorem survival_unit {N p : ℝ} {j : ℕ} (hj : (j:ℝ) ≤ N)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : survival N p j ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun k hk =>
      (law_nonneg hp hj (Nat.le_of_lt_succ (mem_range.mp hk))).1
  · rw [← law_total N p j]
    refine le_add_of_nonneg_left (sum_nonneg fun i hi => sum_nonneg fun k hk => ?_)
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (law_nonneg hp ((Nat.cast_le.mpr hi').trans hj)
      (Nat.le_of_lt_succ (mem_range.mp hk))).2

theorem survival_measurable {N : ℝ} {j : ℕ} (hj : (j:ℝ) ≤ N)
    {p : Ω → ℝ} (hp : Measurable p) : Measurable fun a => survival N (p a) j := by
  unfold survival
  apply Finset.measurable_fun_sum
  intro k hk
  have he : (fun a => alive N (p a) j k) =
      fun a => mass (p a) j k * H N j (balance j k) :=
    funext fun a => alive_eq _ _ _ _ hj (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [he]
  apply Measurable.mul_const
  unfold mass
  exact (((measurable_const.mul (hp.pow_const k)).mul
    ((measurable_const.sub hp).pow_const (j-k))).div_const _)

def mixedSurvival (μ : Measure Ω) (p : Ω → ℝ) (N j : ℕ) :=
  ∫ a, survival N (p a) j ∂μ

theorem mixed_pos (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : Ω → ℝ} (hp : ∀ a, p a ∈ Set.Icc (0:ℝ) 1) {N : ℕ} (hN : 0 < N) :
    0 < ∑ j ∈ range N, mixedSurvival μ p N j := by
  refine sum_pos' (fun j hj => ?_) ⟨0, mem_range.mpr hN, ?_⟩
  · have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr (mem_range.mp hj).le
    exact integral_nonneg fun a => (survival_unit hj' (hp a)).1
  · simp [mixedSurvival, survival, alive]

end ThresholdHC.Tilt
end
