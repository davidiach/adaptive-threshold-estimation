import ThresholdHC.Quintic.Projection
import ThresholdHC.Quintic.Endpoint
import Mathlib.Analysis.Real.Sqrt

/-!
# From gapwise margins to the normalized root mean square bound

The inputs are the cost, the weighted second moment and the signed bias
at each positive gap, together with the bounds on total bias and variance.
All expectations here may use arbitrary probability measures.
-/

noncomputable section
namespace ThresholdHC.Quintic
open MeasureTheory

/-- A gap contributes the requested amount to the norm test once both
margins hold. This allows a nonintegral budget below the comparison budget P. -/
theorem margins_bound {d N P B ρ V : ℝ} (hd : 0 < d) (hN : 0 < N)
    (hB : 0 < B) (hP : B ≤ P) (small : V ≤ ρ^2)
    (large : (d*√N)^2*V ≤ ρ^2/(P/N)) :
    V ≤ (ρ * min 1 (1/(d*√B)))^2 := by
  rcases le_total 1 (1/(d*√B)) with h|h
  · simpa only [min_eq_left h, mul_one] using small
  rw [min_eq_right h]
  have hp := hB.trans_le hP
  calc
    _ ≤ ρ^2/(d^2*P) := by
      rw [mul_pow, Real.sq_sqrt hN.le] at large
      field_simp at large ⊢
      linarith only [large]
    _ ≤ ρ^2/(d^2*B) := div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (mul_le_mul_of_nonneg_left hP (sq_nonneg d))
    _ = _ := by rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hB.le, mul_one_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Scaled cost term used in the projection. -/
def scaledCost (N β c : ℝ) : ℝ := β*c/(2*√N)

/-- Scaled weighted second moment used in the projection. -/
def scaledMoment (N β v : ℝ) : ℝ := v/(2*β*√N)

/-- The product of scaled expectations is exactly the raw variance allowance. -/
theorem variance_scale {N P β : ℝ} (hN : 0 < N) (hP : 0 < P) (hβ : 0 < β)
    (c v : Ω → ℝ) :
    (∫ i, c i ∂μ)/P * (∫ i, v i ∂μ) =
      4*(∫ i, scaledCost N β (c i) ∂μ)*(∫ i, scaledMoment N β (v i) ∂μ)/(P/N) := by
  unfold scaledCost scaledMoment
  rw [integral_div, integral_const_mul, integral_div]
  have hroot := Real.sqrt_pos.mpr hN
  field_simp
  rw [Real.sq_sqrt hN.le]
  ring

/-- The imbalance of the two conditional sign probabilities lies in
the unit interval in absolute value. No fixed sign law is required. -/
theorem signed_bias (σ f : Ω → ℝ) (ms : Measurable σ) (hs : ∀ i, |σ i| ≤ 1)
    (ifn : Integrable f μ) : |∫ i, σ i*f i ∂μ| ≤ ∫ i, |f i| ∂μ := by
  have H (i : Ω) : |σ i*f i| ≤ |f i| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hs i)
  have ih : Integrable (fun i => σ i*f i) μ := by
    refine ifn.abs.mono' (ms.aestronglyMeasurable.mul ifn.aestronglyMeasurable)
      (ae_of_all _ (fun i => ?_))
    rw [Real.norm_eq_abs]
    exact H i
  exact abs_integral_le_integral_abs.trans (integral_mono ih.abs ifn.abs H)

variable [IsProbabilityMeasure μ]

/-- Conditional risk theorem. Use the two conclusions of `interpolate`
for the pointwise margins. The weighted second moment v includes the
duration correction in the renewal bound. -/
theorem risk {N P B β η ρ bias variance mse : ℝ}
    (hN : 0 < N) (hB : 0 < B) (hP : B ≤ P) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hη : 0 < 1-(P/N)*η^2)
    (d f c v : Ω → ℝ) (hd : Measurable d) (hdpos : ∀ i, 0 < d i)
    (ifn : Integrable f μ) (ic : Integrable c μ) (iv : Integrable v μ)
    (hbias : |bias| ≤ ∫ i, |f i| ∂μ)
    (hvar : variance ≤ (∫ i, c i ∂μ)/P * (∫ i, v i ∂μ))
    (hmse : mse ≤ bias^2 + variance)
    (tests : ∀ i,
      let V := projected (P/N) η (f i)
        (scaledCost N β (c i)) (scaledMoment N β (v i))
      V ≤ ρ^2 ∧ (d i*√N)^2*V ≤ ρ^2/(P/N)) :
    √mse ≤ ρ * ∫ i, min 1 (1/(d i*√B)) ∂μ := by
  have hp := hB.trans_le hP
  let w := fun i => min 1 (1/(d i*√B))
  have hw (i : Ω) : 0 ≤ w i := le_min zero_le_one
    (one_div_nonneg.mpr (mul_nonneg (hdpos i).le (Real.sqrt_nonneg _)))
  have mw : Measurable w := measurable_const.min ((hd.mul_const _).const_div _)
  have iw : Integrable w μ := by
    refine (integrable_const (1:ℝ)).mono' mw.aestronglyMeasurable (ae_of_all _ (fun i => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hw i)]
    exact min_le_left _ _
  have H := integral_mixture (div_pos hp hN) hη f (fun i => scaledCost N β (c i))
    (fun i => scaledMoment N β (v i)) (fun i => ρ*w i) ifn
    ((ic.const_mul β).div_const _) (iv.div_const _) (iw.const_mul ρ)
    (fun i => mul_nonneg hρ (hw i))
    (fun i => margins_bound (hdpos i) hN hB hP (tests i).1 (tests i).2)
  rw [integral_const_mul, ← variance_scale hN hp hβ c v] at H
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hρ (integral_nonneg hw), ?_⟩
  apply hmse.trans
  apply le_trans _ H
  exact add_le_add (sq_le_sq' (abs_le.mp hbias).1 (abs_le.mp hbias).2) hvar

end ThresholdHC.Quintic
