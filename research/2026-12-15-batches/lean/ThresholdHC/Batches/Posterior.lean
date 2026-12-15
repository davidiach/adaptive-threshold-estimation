import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior control before a coin reaches its resolution scale

A prefix with at most 1/(2y²) flips cannot increase the posterior
odds of a smaller drift versus a symmetric pair at ±y by more than
a factor of four. The estimate is pointwise in the observed counts.
-/

noncomputable section
namespace ThresholdHC.Batches
open Finset

def like (x : ℝ) (k l : ℕ) := (1+x)^k*(1-x)^l

theorem like_nonneg {x : ℝ} (hx : |x| ≤ 1) (k l : ℕ) : 0 ≤ like x k l := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

theorem like_pos {x : ℝ} (hx : |x| < 1) (k l : ℕ) : 0 < like x k l := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

theorem like_neg (x : ℝ) (k l : ℕ) : like (-x) k l = like x l k := by
  simp [like, sub_eq_add_neg, mul_comm]

private theorem factor (x : ℝ) {k l : ℕ} (h : l ≤ k) :
    like x k l = (1+x)^(k-l) * (1-x^2)^l := by
  have he : 1-x^2 = (1+x)*(1-x) := by ring
  rw [like, he, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem compare_right {x y : ℝ} (hx : |x| ≤ y) (hy : y ≤ 1/2)
    {k l : ℕ} (hn : ((k:ℝ)+l)*y^2 ≤ 1/2) (h : l ≤ k) :
    like x k l ≤ 2 * like y k l := by
  have hy0 := (abs_nonneg x).trans hx
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hxy : x^2 ≤ 1 := by nlinarith
  have hyy : y^2 ≤ 1 := by nlinarith
  have hlo : (1:ℝ)/2 ≤ (1-y^2)^l := by
    have hm : (l:ℝ)*y^2 ≤ 1/2 := by
      exact (mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ k+l by simp) (sq_nonneg y)).trans hn
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(y^2)) l)
    linarith
  have hhi : (1-x^2)^l ≤ 1 := pow_le_one₀ (by linarith) (by nlinarith)
  rw [factor x h, factor y h, mul_left_comm]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (by linarith) (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

theorem like_le {x y : ℝ} (hx : |x| ≤ y) (hy : y ≤ 1/2) (k l : ℕ)
    (hn : ((k:ℝ)+l)*y^2 ≤ 1/2) : like x k l ≤ 2 * (like y k l + like (-y) k l) := by
  have hy0 := (abs_nonneg x).trans hx
  have hp := like_nonneg (show |y| ≤ 1 by rw [abs_of_nonneg hy0]; linarith) k l
  have hm := like_nonneg (show |-y| ≤ 1 by rw [abs_neg,abs_of_nonneg hy0]; linarith) k l
  rcases le_total l k with h|h
  · linarith only [compare_right hx hy hn h,hm]
  · have hh := compare_right (x := -x) (y := y) (by simpa using hx) hy
      (show ((l:ℝ)+k)*y^2 ≤ 1/2 by rw [add_comm]; exact hn) h
    rw [like_neg] at hh
    rw [like_neg y]
    linarith only [hh,hp]

theorem posterior_le {x y p q D : ℝ} (hx : |x| ≤ y) (hy : y ≤ 1/2)
    (k l : ℕ) (hn : ((k:ℝ)+l)*y^2 ≤ 1/2) (hp : 0 < p) (hq : 0 ≤ q)
    (hD : p/2 * (like y k l + like (-y) k l) ≤ D) :
    q * like x k l / D ≤ 4*q/p := by
  have hy0 := (abs_nonneg x).trans hx
  have hy1 : |y| < 1 := by rw [abs_of_nonneg hy0]; linarith
  have ha := like_pos hy1 k l
  have hb := like_pos (show |-y| < 1 by rwa [abs_neg]) k l
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  rw [div_le_div_iff₀ hd hp]
  calc
    _ = q*p*like x k l := by ring
    _ ≤ q*p*(2*(like y k l + like (-y) k l)) :=
      mul_le_mul_of_nonneg_left (like_le hx hy k l hn) (by positivity)
    _ = 4*q*(p/2*(like y k l + like (-y) k l)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

variable {ι : Type*}

def evidence (s : Finset ι) (mass drift : ι → ℝ) (k l : ℕ) :=
  ∑ i ∈ s, mass i * like (drift i) k l

theorem posterior_finset (s : Finset ι) (mass drift : ι → ℝ) {h i j : ι}
    (hh : h ∈ s) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hm : ∀ a ∈ s, 0 ≤ mass a) (hd : ∀ a ∈ s, |drift a| ≤ 1)
    {p y : ℝ} (hp : 0 < p) (hmi : mass i = p/2) (hmj : mass j = p/2)
    (hdi : drift i = y) (hdj : drift j = -y)
    (hx : |drift h| ≤ y) (hy : y ≤ 1/2)
    (k l : ℕ) (hn : ((k:ℝ)+l)*y^2 ≤ 1/2) :
    mass h * like (drift h) k l / evidence s mass drift k l ≤ 4 * mass h / p := by
  classical
  apply posterior_le hx hy k l hn hp (hm h hh)
  have hsub : ({i,j} : Finset ι) ⊆ s := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact hi
    · exact hj
  have ha : (∑ a ∈ ({i,j} : Finset ι), mass a * like (drift a) k l) ≤
      evidence s mass drift k l :=
    sum_le_sum_of_subset_of_nonneg hsub
      (fun a ha _ => mul_nonneg (hm a ha) (like_nonneg (hd a ha) _ _))
  rwa [sum_pair hij, hdi, hdj, hmi, hmj, ← mul_add] at ha

end ThresholdHC.Batches
