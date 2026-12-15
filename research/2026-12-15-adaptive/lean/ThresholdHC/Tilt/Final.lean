import ThresholdHC.Tilt.Original
import ThresholdHC.Tilt.Stationary

/-!
# A uniform mean age bound for the tilted coin policy
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

theorem survival_adjusted {N j : ℕ} (hj : j ≤ N) (p : ℝ) :
    tiltedSurvival (fun k => fair k * normalized p k) N j = survival N p j := by
  simp only [fair_mul_normalized]
  by_cases h : j = 0
  · subst j
    simp [tiltedSurvival, original, survival, alive, mass]
  exact (survival_eq N p j (Nat.pos_of_ne_zero h) (Nat.cast_le.mpr hj)).symm

/-- At every positive integer cap and under any law of the heads probability,
the mean of the stationary age law is at most 36.3 percent of the cap. -/
theorem tilted_age (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hmeas : Measurable p) (hp : ∀ a, p a ∈ Set.Icc (0:ℝ) 1)
    {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ range N, (j:ℝ)*mixedSurvival μ p N j) /
      (∑ j ∈ range N, mixedSurvival μ p N j) ≤ 0.363*N := by
  have he (j) (hj : j ∈ range N) :
      survivalMix μ fair (fun a => normalized (p a)) N j = mixedSurvival μ p N j := by
    simp only [survivalMix, mixedSurvival, survival_adjusted (mem_range.mp hj).le]
  have hs := sum_congr rfl he
  rw [← hs, ← sum_congr (s₁ := range N) (s₂ := range N)
    (f := fun j => (j:ℝ)*survivalMix μ fair (fun a => normalized (p a)) N j)
    (g := fun j => (j:ℝ)*mixedSurvival μ p N j) rfl
    (fun j hj => congrArg ((j:ℝ)*·) (he j hj))]
  refine stationary_age μ hN fair (fun a => p a-1/2) (fun a => normalized (p a))
    (fun j _ => fair_pos j) fair_rec (fun a => norm_zero (p a)) (fun a => norm_one (p a))
    (fun a j _ => norm_nonneg (hp a) j) (fun a j hj _ => norm_step (p a) j hj) ?_ ?_
  · intro j hj
    have hj' : (j:ℝ) ≤ N := Nat.cast_le.mpr hj.le
    simp only [survival_adjusted hj.le]
    refine (integrable_const (1:ℝ)).mono' (survival_measurable hj' hmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (survival_unit hj' (hp a)).1]
    exact (survival_unit hj' (hp a)).2
  · rw [hs]
    exact mixed_pos μ hp hN

end ThresholdHC.Tilt
end
