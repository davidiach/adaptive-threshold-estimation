import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sign reduction for a two-label pilot rule

The two labels are drawn independently from one population. Their signs
may depend arbitrarily on their magnitudes. The coefficient h for the first
sign can depend on both labels. The same coefficient applied to the
swapped pair multiplies the second sign in the symmetrized first moment.
-/

noncomputable section
namespace ThresholdHC.Deep
open MeasureTheory

private theorem residual_nonneg {u x : ℝ} (hu : |u| ≤ 1) (hx : |x| ≤ 1) :
    0 ≤ 1-u*x := by
  apply sub_nonneg.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul hu hx (abs_nonneg x) zero_le_one

/-- Eliminate both signed coefficients before taking expectations.
The terms involving only the signs integrate to minus the squared
population mean sign. -/
theorem pilot_pair {s t u h k V first second bound ε : ℝ}
    (hu : |u| ≤ 1) (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hh : h ≤ 1/2-ε/4) (hk : k ≤ 1/2-ε/4)
    (hf : first = (h*s+k*t)/2)
    (hv : second ≤ V + ε*(1-s*t)/2)
    (hb : 1-h-k+V ≤ bound) :
    second - 2*u*first ≤ bound - (u*(1/2-ε/4))*(s+t) - (ε/2)*(s*t) := by
  rw [hf]
  linarith only [hv, hb, mul_le_mul_of_nonneg_right hh (residual_nonneg hu hs),
    mul_le_mul_of_nonneg_right hk (residual_nonneg hu ht)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A pointwise all-positive risk bound and uniform bounds on the two
sign coefficients imply the squared risk bound for arbitrary joint
distributions of signs and magnitudes. -/
theorem pilot_signed_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s w : Ω → ℝ) (h V first second : Ω × Ω → ℝ) (C ε : ℝ)
    (is : Integrable s μ) (iw : Integrable w μ)
    (i₁ : Integrable first (μ.prod μ)) (i₂ : Integrable second (μ.prod μ))
    (hs : ∀ i, |s i| ≤ 1)
    (hh : ∀ x, h x ≤ 1/2-ε/4)
    (hf : ∀ x, first x = (h x * s x.1 + h x.swap * s x.2)/2)
    (hv : ∀ x, second x ≤ V x + ε*(1-s x.1*s x.2)/2)
    (hb : ∀ x, 1-h x-h x.swap+V x ≤ (2*C)^2*w x.1*w x.2) :
    (∫ x, second x ∂μ.prod μ) - 2*(∫ i, s i ∂μ)*(∫ x, first x ∂μ.prod μ) +
      (∫ i, s i ∂μ)^2 ≤ (2*C)^2 * (∫ i, w i ∂μ)^2 := by
  let u := ∫ i, s i ∂μ
  have hu : |u| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h := integral_mono (μ := μ) (integrable_const (-1:ℝ)) is fun i =>
        (abs_le.mp (hs i)).1
      simpa only [integral_const, probReal_univ, one_smul] using h
    · have h := integral_mono (μ := μ) is (integrable_const (1:ℝ)) fun i =>
        (abs_le.mp (hs i)).2
      simpa only [integral_const, probReal_univ, one_smul] using h
  have iww := (iw.mul_prod iw).const_mul ((2*C)^2)
  have iadd : Integrable (fun x => u*(1/2-ε/4)*(s x.1+s x.2)) (μ.prod μ) :=
    ((is.comp_fst μ).add (is.comp_snd μ)).const_mul (u*(1/2-ε/4))
  have iss := (is.mul_prod is).const_mul (ε/2)
  have hsum : (∫ x, second x - 2*u*first x ∂μ.prod μ) ≤
      ∫ x, (2*C)^2*(w x.1*w x.2) - (u*(1/2-ε/4))*(s x.1+s x.2) -
        (ε/2)*(s x.1*s x.2) ∂μ.prod μ := by
    refine integral_mono (i₂.sub (i₁.const_mul _)) ((iww.sub' iadd).sub iss) fun x => ?_
    exact pilot_pair hu (hs x.1) (hs x.2) (hh x) (hh x.swap) (hf x) (hv x)
      (by rw [← mul_assoc]; exact hb x)
  rw [integral_sub i₂ (i₁.const_mul _), integral_sub (iww.sub' iadd) iss,
    integral_sub iww iadd, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_add (is.comp_fst μ) (is.comp_snd μ),
    integral_prod_mul, integral_prod_mul, integral_fun_fst, integral_fun_snd,
    probReal_univ, one_smul] at hsum
  unfold u at hsum
  linarith only [hsum]

end ThresholdHC.Deep
end
