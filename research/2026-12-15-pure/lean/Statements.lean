import ThresholdHC.Pure.Kernel
import ThresholdHC.Pure.Crossing
import ThresholdHC.Pure.Maximum

/-! Restatements of the main formal results. -/
set_option autoImplicit false
open MeasureTheory ThresholdHC.Pure

example {A c t : ℝ} (ha : 7 ≤ A) (hb : A ≤ 9)
    (hc : 0 < c) (hu : c ≤ 0.001) (ht : 0 < t) (hs : t ≤ 2) :
    0 < P A c t - W c t * Real.log t :=
  small_positive ha hb hc hu ht hs

example {A c t : ℝ} (ha : 7 ≤ A) (hb : A ≤ 9)
    (hc : 0 < c) (hu : c ≤ 0.001) (ht : 2 ≤ t) :
    0 < Q A c t :=
  large_positive ha hb hc hu ht

example {μ : Measure ℝ} {H : ℝ → ℝ} {y₀ : ℝ} {a u : ℝ} (hu : u ≠ a)
    (ia : Integrable (fun y => Real.exp (-(y-a)^2/2) * H y) μ)
    (iu : Integrable (fun y => Real.exp (-(y-u)^2/2) * H y) μ)
    (hz : (∫ y, Real.exp (-(y-a)^2/2) * H y ∂μ) = 0)
    (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0) :
    (u-a) * (∫ y, Real.exp (-(y-u)^2/2) * H y ∂μ) < 0 :=
  gaussian_crossing hu ia iu hz hs hn

example {μ : Measure ℝ} {a k y₀ : ℝ} {H J : ℝ → ℝ}
    (ha : 0 < a) (hk : 0 < k)
    (hi : ∀ u > 0, Integrable (fun y => Real.exp (-(y-u)^2/2) * H y) μ)
    (hz : (∫ y, Real.exp (-(y-a)^2/2) * H y ∂μ) = 0)
    (hs : ∀ᵐ y ∂μ, H y * (y - y₀) ≤ 0)
    (hn : ¬ ∀ᵐ y ∂μ, H y * (y - y₀) = 0)
    (hd : ∀ u > 0, HasDerivAt J
      (k * u * (∫ y, Real.exp (-(y-u)^2/2) * H y ∂μ)) u)
    {u : ℝ} (hu : 0 < u) (hne : u ≠ a) : J u < J a :=
  gaussian_maximum ha hk hi hz hs hn hd hu hne
