import ThresholdHC.Universal.BalanceRatio
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixtures of capped balance walks

The renewal and stationary-age bounds apply for every gap distribution.
We integrate linear tests of the uncapped survival probabilities, then
truncate at the common cap.
-/

noncomputable section
namespace ThresholdHC.Universal
open MeasureTheory Renewal

theorem g_measurable (n : ℕ) : Measurable (fun r : ℝ => g r n) := by
  unfold g Likelihood.word
  fun_prop

theorem gap_drift_sq {d : ℝ} (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) : (2*d)^2 ≤ 1 := by
  have hp := hd.1
  have hu := hd.2
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem g_integrable (d : Ω → ℝ) (hd : Measurable d)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (i : ℕ) :
    Integrable (fun a => g (2*d a) i) μ := by
  have h : Measurable (fun a => g (2*d a) i) := (g_measurable i).comp (measurable_const.mul hd)
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable (ae_of_all _ (fun a => ?_))
  change ‖g (2*d a) i‖ ≤ 1
  have hr := gap_drift_sq (hd' a)
  rw [Real.norm_eq_abs, abs_of_pos (g_pos hr i)]
  exact g_le_one hr i

theorem mixed_regular {N : ℕ} (hN : 0 < N) (d : Ω → ℝ) (hd : Measurable d)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) :
    Regular N (fun i => if i < N then ∫ a, g (2*d a) i ∂μ else 0) := by
  have hi := g_integrable μ d hd hd'
  have hr (a : Ω) := gap_drift_sq (hd' a)
  refine g_mixture hN (fun i => ∫ a, g (2*d a) i ∂μ) ?_ ?_ ?_ ?_
  · simp [g_zero]
  · intro i
    apply (integral_pos_iff_support_of_nonneg (fun a => (g_pos (hr a) i).le) (hi i)).2
    have hs : (Function.support fun a => g (2*d a) i) = Set.univ := by
      ext a
      simp only [Function.mem_support, ne_eq, (g_pos (hr a) i).ne', not_false_eq_true,
        Set.mem_univ]
    simp [hs]
  · intro i
    have h := integral_mono ((hi (i+1)).const_mul (2*i+2:ℝ)) ((hi i).const_mul (2*i+1:ℝ))
      (fun a => g_ratio (hr a) i)
    simpa only [integral_const_mul] using h
  · intro i x
    have hx := (hi i).const_mul (x^2)
    have h := integral_mono ((hi (i+1)).const_mul (2*x)) (hx.add (hi (i+2)))
      (fun a => g_test (hr a) i x)
    simpa only [Pi.add_apply, integral_add hx (hi (i+2)), integral_const_mul] using h

end ThresholdHC.Universal
end
