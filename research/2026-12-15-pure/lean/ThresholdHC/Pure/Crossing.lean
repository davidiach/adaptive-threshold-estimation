import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-!
# Transferring a single sign change by a likelihood ratio

The score H is nonnegative to the left of y₀ and nonpositive to the right.
At a reference law where the integral vanishes, increasing reweighting
makes the integral nonpositive. Strictness only requires that the score
be nonzero off the crossing on a set of positive measure.
-/

noncomputable section
namespace ThresholdHC.Pure
open MeasureTheory

variable {μ : Measure ℝ} {H w : ℝ → ℝ} {y₀ : ℝ}

private theorem crossing_compare (hw : Monotone w)
    (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0) :
    (fun y => w y * H y) ≤ᵐ[μ] (fun y => w y₀ * H y) := by
  filter_upwards [hs] with y hy
  rcases lt_trichotomy y y₀ with h | h | h
  · exact mul_le_mul_of_nonneg_right (hw h.le)
      (nonneg_of_mul_nonpos_left hy (sub_neg.mpr h))
  · exact le_of_eq (by rw [h])
  · exact mul_le_mul_of_nonpos_right (hw h.le)
      (nonpos_of_mul_nonpos_left hy (sub_pos.mpr h))

theorem crossing_nonpos (hi : Integrable H μ) (iw : Integrable (fun y => w y * H y) μ)
    (hz : (∫ y, H y ∂μ) = 0) (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hw : Monotone w) :
    (∫ y, w y * H y ∂μ) ≤ 0 := by
  have h := integral_mono_ae iw (hi.const_mul (w y₀)) (crossing_compare hw hs)
  rwa [integral_const_mul, hz, mul_zero] at h

theorem crossing_nonneg (hi : Integrable H μ) (iw : Integrable (fun y => w y * H y) μ)
    (hz : (∫ y, H y ∂μ) = 0) (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hw : Antitone w) :
    0 ≤ ∫ y, w y * H y ∂μ := by
  have iw' : Integrable (fun y => -w y * H y) μ := by
    simp only [neg_mul]
    exact iw.neg
  have hw' : Monotone (fun y => -w y) := fun _ _ h => neg_le_neg (hw h)
  simpa only [neg_mul, integral_neg, neg_nonpos] using crossing_nonpos hi iw' hz hs hw'

theorem crossing_neg (hi : Integrable H μ) (iw : Integrable (fun y => w y * H y) μ)
    (hz : (∫ y, H y ∂μ) = 0) (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0) (hw : StrictMono w) :
    (∫ y, w y * H y ∂μ) < 0 := by
  refine lt_of_le_of_ne (crossing_nonpos hi iw hz hs hw.monotone) ?_
  intro he
  have heq : (∫ y, w y * H y ∂μ) = ∫ y, w y₀ * H y ∂μ := by
    rw [integral_const_mul, hz, mul_zero, he]
  have hae := (integral_eq_iff_of_ae_le iw (hi.const_mul (w y₀))
    (crossing_compare hw.monotone hs)).mp heq
  apply hn
  filter_upwards [hae] with y hy
  by_cases h : H y = 0
  · rw [h, zero_mul]
  · have h' : y = y₀ := hw.injective (mul_right_cancel₀ h hy)
    rw [h', sub_self, mul_zero]

theorem crossing_pos (hi : Integrable H μ) (iw : Integrable (fun y => w y * H y) μ)
    (hz : (∫ y, H y ∂μ) = 0) (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0) (hw : StrictAnti w) :
    0 < ∫ y, w y * H y ∂μ := by
  have iw' : Integrable (fun y => -w y * H y) μ := by
    simp only [neg_mul]
    exact iw.neg
  have hw' : StrictMono (fun y => -w y) := fun _ _ h => neg_lt_neg (hw h)
  simpa only [neg_mul, integral_neg, neg_lt_zero] using crossing_neg hi iw' hz hs hn hw'

/-- For Gaussian shifts, the integral of a centered single-crossing score
has the opposite sign to the displacement. With Lebesgue measure the
integrals are the Gaussian expectations times the common positive
normalization factor. -/
theorem gaussian_crossing {a u : ℝ} (hu : u ≠ a)
    (ia : Integrable (fun y => Real.exp (-(y-a)^2/2) * H y) μ)
    (iu : Integrable (fun y => Real.exp (-(y-u)^2/2) * H y) μ)
    (hz : (∫ y, Real.exp (-(y-a)^2/2) * H y ∂μ) = 0)
    (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0) :
    (u-a) * (∫ y, Real.exp (-(y-u)^2/2) * H y ∂μ) < 0 := by
  let w (y : ℝ) := Real.exp ((u-a)*y + (a^2-u^2)/2)
  let f (y : ℝ) := Real.exp (-(y-a)^2/2) * H y
  have he : (fun y => Real.exp (-(y-u)^2/2) * H y) = (fun y => w y * f y) := by
    funext y
    dsimp only [w, f]
    rw [← mul_assoc, ← Real.exp_add, show -(y-u)^2/2 =
      (u-a)*y + (a^2-u^2)/2 + -(y-a)^2/2 by ring]
  have hs' : ∀ᵐ y ∂μ, f y * (y-y₀) ≤ 0 := by
    filter_upwards [hs] with y hy
    dsimp only [f]
    rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hy
  have hn' : ¬ ∀ᵐ y ∂μ, f y * (y-y₀) = 0 := by
    intro h
    apply hn
    filter_upwards [h] with y hy
    dsimp only [f] at hy
    rw [mul_assoc] at hy
    exact (mul_eq_zero.mp hy).resolve_left (Real.exp_pos _).ne'
  rw [he] at iu ⊢
  rcases hu.lt_or_gt with h | h
  · have hw : StrictAnti w := by
      intro x y hxy
      exact Real.exp_lt_exp.mpr
        (add_lt_add_left (mul_lt_mul_of_neg_left hxy (sub_neg.mpr h)) _)
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h) (crossing_pos ia iu hz hs' hn' hw)
  · have hw : StrictMono w := by
      intro x y hxy
      exact Real.exp_lt_exp.mpr
        (add_lt_add_left (mul_lt_mul_of_pos_left hxy (sub_pos.mpr h)) _)
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h) (crossing_neg ia iu hz hs' hn' hw)

end ThresholdHC.Pure
end
