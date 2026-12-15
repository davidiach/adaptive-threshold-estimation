import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affinity of two batched experiments

In the reference experiment the rarest type gives fair flips. A row
records the latent types, the other types' signs and the transcript.
Only the rarest type contributes to the product of the two likelihood
ratios. Clipping the corresponding loss at one gives a bound in terms
of N, the total number of flips of that type.
-/

noncomputable section
namespace ThresholdHC.Batches
open Finset

variable {ι : Type*}

private theorem discount_lower {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 - min 1 (δ^2 * n) ≤ Real.sqrt ((1 - δ^2/4)^n) := by
  have he : δ^2 ≤ 1 := by nlinarith
  rcases min_choice (1 : ℝ) (δ^2 * n) with h | h
  · rw [h, sub_self]
    exact Real.sqrt_nonneg _
  rw [h]
  refine le_trans ?_ (Real.le_sqrt_self_iff.mpr
    (pow_le_one₀ (by linarith) (by nlinarith)))
  rw [sub_eq_add_neg (1 : ℝ) (δ^2/4)]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(δ^2/4)) n)
  linarith only [show 0 ≤ δ^2 * n by positivity]

/-- The expected capped count controls the loss of affinity. -/
theorem affinity_lower (s : Finset ι) (q p r : ι → ℝ) (N : ι → ℕ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
    (hprod : ∀ i ∈ s, p i * r i = (1-δ^2/4)^(N i)) :
    1 - (∑ i ∈ s, q i * min 1 (δ^2 * N i)) ≤
      ∑ i ∈ s, q i * Real.sqrt (p i * r i) := by
  nth_rw 1 [← h1]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [hprod i hi]
  simpa only [mul_sub, mul_one] using
    mul_le_mul_of_nonneg_left (discount_lower hd hd' (N i)) (hq i hi)

private theorem paired_loss {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (z a b t : ℝ) :
    2*t*(a-b)*Real.sqrt (p*r) - t^2*(p+r) ≤ p*(z-a)^2 + r*(z-b)^2 := by
  rw [Real.sqrt_mul hp, ← Real.sq_sqrt hp, ← Real.sq_sqrt hr,
    Real.sqrt_sq (Real.sqrt_nonneg p), Real.sqrt_sq (Real.sqrt_nonneg r)]
  linarith only [sq_nonneg (Real.sqrt p * (z-a) + t * Real.sqrt r),
    sq_nonneg (Real.sqrt r * (z-b) - t * Real.sqrt p)]

/-- The average squared loss bound is preserved by mixing estimators
with a common seed distribution. The report need not be clipped. -/
theorem affinity_mse_of_le (s : Finset ι) (q p r z : ι → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hp1 : ∑ i ∈ s, q i * p i = 1) (hr1 : ∑ i ∈ s, q i * r i = 1)
    {a b A : ℝ} (hab : b ≤ a) (hA : 0 ≤ A)
    (haff : A ≤ ∑ i ∈ s, q i * Real.sqrt (p i * r i)) :
    (A*(a-b)/2)^2 ≤
      ((∑ i ∈ s, q i * p i * (z i-a)^2) + (∑ i ∈ s, q i * r i * (z i-b)^2))/2 := by
  let t := A*(a-b)/2
  have ht : 0 ≤ 2*t*(a-b) := by
    have := sub_nonneg.mpr hab
    unfold t
    positivity
  have hh :
      2*t*(a-b) * (∑ i ∈ s, q i * Real.sqrt (p i * r i)) -
        t^2 * ((∑ i ∈ s, q i * p i) + (∑ i ∈ s, q i * r i)) ≤
      (∑ i ∈ s, q i * p i * (z i-a)^2) + (∑ i ∈ s, q i * r i * (z i-b)^2) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left
      (paired_loss (hp i hi) (hr i hi) (z i) a b t) (hq i hi)]
  rw [hp1, hr1] at hh
  have hm := mul_le_mul_of_nonneg_left haff ht
  unfold t at hh hm
  linarith only [hh, hm]

section SevenEighths

variable (s : Finset ι) (q p r : ι → ℝ) (N : ι → ℕ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h1 : ∑ i ∈ s, q i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hp1 : ∑ i ∈ s, q i * p i = 1) (hr1 : ∑ i ∈ s, q i * r i = 1)
    (hprod : ∀ i ∈ s, p i * r i = (1-δ^2/4)^(N i))
    (hloss : ∑ i ∈ s, q i * min 1 (δ^2 * N i) ≤ 1/8)

include hd hd' hq h1 hp hr hp1 hr1 hprod hloss

theorem affinity_mse (z : ι → ℝ) {a b : ℝ} (hab : b ≤ a) :
    (7/8*(a-b)/2)^2 ≤
      ((∑ i ∈ s, q i * p i * (z i-a)^2) + (∑ i ∈ s, q i * r i * (z i-b)^2))/2 := by
  apply affinity_mse_of_le s q p r z hq hp hr hp1 hr1 hab (by norm_num)
  linarith only [hloss, affinity_lower s q p r N hd hd' hq h1 hprod]

theorem affinity_rms (z : ι → ℝ) {a b : ℝ} (hab : b ≤ a) :
    7/8*(a-b)/2 ≤ max (Real.sqrt (∑ i ∈ s, q i * p i * (z i-a)^2))
      (Real.sqrt (∑ i ∈ s, q i * r i * (z i-b)^2)) := by
  have hh := affinity_mse s q p r N hd hd' hq h1 hp hr hp1 hr1 hprod hloss z hab
  rcases le_total (∑ i ∈ s, q i * p i * (z i-a)^2)
      (∑ i ∈ s, q i * r i * (z i-b)^2) with h | h
  · exact le_max_of_le_right (Real.le_sqrt_of_sq_le (by linarith only [h, hh]))
  · exact le_max_of_le_left (Real.le_sqrt_of_sq_le (by linarith only [h, hh]))

end SevenEighths
end ThresholdHC.Batches
end
