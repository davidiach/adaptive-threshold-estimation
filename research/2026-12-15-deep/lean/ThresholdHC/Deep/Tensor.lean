import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tensorization for two binary experiments

The residual is four times the minimum equally weighted squared risk
for the two targets 1 and 0. For a product of experiments it is at
least the product of the residuals if one experiment has a symmetry
interchanging its two laws. We allow zero masses, assigning a zero
contribution to rows null under both laws.
-/

noncomputable section
namespace ThresholdHC.Deep
open Finset

variable {Ω Γ : Type*}

def tensorWeight (p : Ω → ℝ) (q : Γ → ℝ) (x : Ω × Γ) := p x.1 * q x.2

variable [Fintype Ω] [Fintype Γ]

def residual (p r : Ω → ℝ) : ℝ := ∑ x, 2 * p x * r x / (p x + r x)

private theorem paired_term {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    2 * (2*a*b/(a+b) * (2*c*d/(c+d))) ≤
      2*(a*c)*(b*d)/(a*c+b*d) + 2*(b*c)*(a*d)/(b*c+a*d) := by
  rcases ha.eq_or_lt with h | ha
  · simp [← h]
  rcases hb.eq_or_lt with h | hb
  · simp [← h]
  rcases hc.eq_or_lt with h | hc
  · simp [← h]
  rcases hd.eq_or_lt with h | hd
  · simp [← h]
  field_simp
  linarith only [sq_nonneg (a*c + b*d - (b*c + a*d))]

/-- Pair a row of the first experiment with the row of exchanged signs.
The second experiment can be asymmetric. -/
theorem residual_tensor (p r : Ω → ℝ) (q s : Γ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ j, 0 ≤ q j) (hs : ∀ j, 0 ≤ s j)
    (σ : Ω ≃ Ω) (h₁ : ∀ i, p (σ i) = r i) (h₀ : ∀ i, r (σ i) = p i) :
    residual p r * residual q s ≤
      residual (tensorWeight p q) (tensorWeight r s) := by
  let f (i : Ω) (j : Γ) :=
    2*(p i*q j)*(r i*s j)/(p i*q j + r i*s j)
  have he : (∑ i, ∑ j, f (σ i) j) = ∑ i, ∑ j, f i j :=
    Equiv.sum_comp σ (fun i => ∑ j, f i j)
  have h : 2 * (residual p r * residual q s) ≤
      (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f (σ i) j) := by
    unfold residual
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold f
    rw [h₁, h₀]
    exact paired_term (hp i) (hr i) (hq j) (hs j)
  rw [he] at h
  have ht : residual (tensorWeight p q) (tensorWeight r s) = ∑ i, ∑ j, f i j :=
    Fintype.sum_prod_type _
  rw [ht]
  linarith only [h]

private theorem term_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (2*a*b/(a+b)) ≤ a+b := by
  rcases ha.eq_or_lt with h | ha
  · simpa [← h] using hb
  field_simp
  linarith only [sq_nonneg (a-b)]

theorem residual_le_one (p r : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ i, r i = 1) :
    residual p r ≤ 1 := by
  have h : 2 * residual p r ≤ ∑ i, (p i + r i) := by
    rw [residual, mul_sum]
    exact sum_le_sum fun i _ => term_upper (hp i) (hr i)
  rw [sum_add_distrib, hp1, hr1] at h
  linarith only [h]

/-- For normalized laws the complementary quantity is subadditive. -/
theorem residual_loss_tensor (p r : Ω → ℝ) (q s : Γ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ j, 0 ≤ q j) (hs : ∀ j, 0 ≤ s j)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ i, r i = 1)
    (hq1 : ∑ j, q j = 1) (hs1 : ∑ j, s j = 1)
    (σ : Ω ≃ Ω) (h₁ : ∀ i, p (σ i) = r i) (h₀ : ∀ i, r (σ i) = p i) :
    1 - residual (tensorWeight p q) (tensorWeight r s) ≤
      (1 - residual p r) + (1 - residual q s) := by
  have h := mul_nonneg (sub_nonneg.mpr (residual_le_one p r hp hr hp1 hr1))
    (sub_nonneg.mpr (residual_le_one q s hq hs hq1 hs1))
  linarith only [h, residual_tensor p r q s hp hr hq hs σ h₁ h₀]

private theorem split_loss {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (z a b : ℝ) :
    p*(z-a)^2 + r*(z-b)^2 =
      (2*p*r/(p+r)) * ((a-b)^2/2) + (p+r)*(z - (p*a+r*b)/(p+r))^2 := by
  rcases hp.eq_or_lt with h | hp
  · rcases hr.eq_or_lt with e | hr
    · simp [← h, ← e]
    · rw [← h]
      field_simp
      ring
  field_simp
  ring

/-- Exact Bayes risk and the excess from using a different report.
The targets a and b may be any real numbers. -/
theorem residual_decomposition (p r z : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) (a b : ℝ) :
    ((∑ i, p i * (z i-a)^2) + (∑ i, r i * (z i-b)^2))/2 =
      residual p r * (a-b)^2 / 4 +
        (∑ i, (p i + r i) * (z i - (p i*a+r i*b)/(p i+r i))^2)/2 := by
  rw [← sum_add_distrib]
  simp_rw [fun i => split_loss (hp i) (hr i) (z i) a b]
  rw [sum_add_distrib, ← sum_mul, residual]
  ring

theorem residual_bayes (p r z : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) :
    residual p r / 4 ≤ ((∑ i, p i * (z i-1)^2) + (∑ i, r i * (z i)^2))/2 := by
  have he := residual_decomposition p r z hp hr 1 0
  simp only [sub_zero, one_pow, mul_one, mul_zero, add_zero] at he
  rw [he]
  refine le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => ?_) (by norm_num))
  exact mul_nonneg (add_nonneg (hp i) (hr i)) (sq_nonneg _)

end ThresholdHC.Deep
end
