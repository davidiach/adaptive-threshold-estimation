import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ThresholdHC.Pure.Crossing

namespace ThresholdHC.Pure
open MeasureTheory

/-- A positive stationary point is the unique maximizer on the positive
half-line, given the integral formula for the derivative. The positive
constant k allows for Gaussian normalization. -/
theorem gaussian_maximum {μ : Measure ℝ} {a k y₀ : ℝ} {H J : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k)
    (hi : ∀ u > 0, Integrable (fun y => Real.exp (-(y-u)^2/2) * H y) μ)
    (hz : (∫ y, Real.exp (-(y-a)^2/2) * H y ∂μ) = 0)
    (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0)
    (hd : ∀ u > 0, HasDerivAt J
      (k * u * (∫ y, Real.exp (-(y-u)^2/2) * H y ∂μ)) u)
    {u : ℝ} (hu : 0 < u) (hne : u ≠ a) : J u < J a := by
  have hc : ContinuousOn J (Set.Ioi 0) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  rcases hne.lt_or_gt with h | h
  · have hm : StrictMonoOn J (Set.Icc u a) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc u a)
        (hc.mono fun _ hx => hu.trans_le hx.1) ?_
      rw [interior_Icc]
      intro x hx
      have hxp := hu.trans hx.1
      rw [(hd x hxp).deriv]
      exact mul_pos (mul_pos hk hxp) (pos_of_mul_neg_right
        (gaussian_crossing hx.2.ne (hi a ha) (hi x hxp) hz hs hn)
        (sub_nonpos.mpr hx.2.le))
    exact hm (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h
  · have hm : StrictAntiOn J (Set.Icc a u) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a u)
        (hc.mono fun _ hx => ha.trans_le hx.1) ?_
      rw [interior_Icc]
      intro x hx
      have hxp := ha.trans hx.1
      rw [(hd x hxp).deriv]
      apply mul_neg_of_pos_of_neg (mul_pos hk hxp)
      have hs' := gaussian_crossing hx.1.ne' (hi a ha) (hi x hxp) hz hs hn
      exact lt_of_not_ge fun h' => hs'.not_ge (mul_nonneg (sub_nonneg.mpr hx.1.le) h')
    exact hm (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h

end ThresholdHC.Pure
