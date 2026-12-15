import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted loss from hard labels in batched sampling

For each label the potential is the cumulative number of flips times
the squared scale, truncated at one. Only labels below the threshold
before a batch can increase this potential. The expected charges over
successive batches admit a geometric bound.
-/

namespace ThresholdHC.Batches
open Finset

/-- An observation is charged only if its label was light at the start
of the batch. The algebra needs only a nonnegative starting count. -/
theorem crossing_step {n m s t : ℝ} (hn : 0 ≤ n) (ht : 0 < t) (hts : t ≤ s) :
    min 1 (t^2*m) ≤ min 1 (s^2*n) + (if s^2*n ≤ 1 then m-n else 0)*t^2 := by
  by_cases h : s^2*n ≤ 1
  · rw [ite_eq_left h, min_eq_right h]
    apply (min_le_right _ _).trans
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hts 2) hn]
  · rw [ite_eq_right h, min_eq_left (le_of_not_ge h), zero_mul, add_zero]
    exact min_le_left _ _

/-- The truncated loss on all hard flips is bounded by the sum of
the separately truncated label losses. -/
theorem min_sum {ι : Type*} (H : Finset ι) (a : ι → ℝ) (δ : ℝ)
    (ha : ∀ i ∈ H, 0 ≤ a i) :
    min 1 (δ^2 * ∑ i ∈ H, a i) ≤ ∑ i ∈ H, min 1 (δ^2 * a i) := by
  by_cases h : ∀ i ∈ H, δ^2 * a i ≤ 1
  · refine (min_le_right _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun i hi => (min_eq_right (h i hi)).ge)
  · push Not at h
    obtain ⟨i, hi, hh⟩ := h
    refine (min_le_left _ _).trans ?_
    have e := single_le_sum (f := fun i => min 1 (δ^2*a i))
      (fun j hj => le_min zero_le_one (mul_nonneg (sq_nonneg _) (ha j hj))) hi
    rwa [min_eq_left hh.le] at e

/-- Pathwise bound for any finite set H of hard labels and real
cumulative flip counts a. This also covers zero rounds. -/
theorem telescope {ι : Type*} (H : Finset ι) (a : ℕ → ι → ℝ) (t : ℕ → ℝ)
    (R : ℕ) {δ : ℝ}
    (h0 : ∀ i ∈ H, a 0 i = 0)
    (ha : ∀ j ≤ R, ∀ i ∈ H, 0 ≤ a j i)
    (ht : ∀ j < R, 0 < t (j+1))
    (hmono : ∀ j < R, t (j+1) ≤ t j)
    (hend : t R = δ) :
    min 1 (δ^2 * ∑ i ∈ H, a R i) ≤
      ∑ j ∈ range R, (∑ i ∈ H, if (t j)^2*a j i ≤ 1 then a (j+1) i - a j i else 0)
        * (t (j+1))^2 := by
  subst δ
  refine (min_sum H _ _ (ha R le_rfl)).trans ?_
  simp_rw [sum_mul]
  rw [sum_comm (s := range R)]
  apply sum_le_sum
  intro i hi
  suffices hh : ∀ k ≤ R, min 1 ((t k)^2 * a k i) ≤
      ∑ j ∈ range k, (if (t j)^2*a j i ≤ 1 then a (j+1) i - a j i else 0) * (t (j+1))^2 from
    hh R le_rfl
  intro k hk
  induction k with
  | zero => simp [h0 i hi]
  | succ k ih =>
    rw [sum_range_succ]
    exact (crossing_step (ha k (by omega) i hi) (ht k hk) (hmono k hk)).trans
      (add_le_add_left (ih (by omega)) _)

private theorem geometric (R : ℕ) :
    (∑ j ∈ range R, 1/(2:ℝ)^(R-1-j)) ≤ 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    have h : (∑ j ∈ range R, 1/(2:ℝ)^(R+1-1-j)) =
        (∑ j ∈ range R, 1/(2:ℝ)^(R-1-j))/2 := by
      rw [div_eq_mul_inv (∑ _j ∈ range R, _), sum_mul]
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show R+1-1-j = R-1-j+1 by omega, pow_succ, div_mul_eq_div_div, div_eq_mul_inv _ (2:ℝ)]
    rw [h, show R+1-1-R = 0 by omega, pow_zero, div_one]
    linarith

/-- The scale inequality absorbs one copy of the batch weight and
leaves a summable geometric series. -/
theorem expected_loss {R : ℕ} {B δ L : ℝ} {t loss : ℕ → ℝ}
    (hB : 0 < B) (hd : 0 < δ) (hL : 0 ≤ L)
    (ht : ∀ j < R, 0 < t j)
    (hscale : ∀ j < R, ((2:ℝ)^(R-1-j))^2 * (t (j+1))^2 ≤ 4*L*t j)
    (hloss : ∀ j < R, loss j ≤ (4*B*δ/t j)*2^(R-1-j)*(t (j+1))^2) :
    (∑ j ∈ range R, loss j) ≤ 32*B*δ*L := by
  calc
    _ ≤ ∑ j ∈ range R, (16*B*δ*L)*(1/(2:ℝ)^(R-1-j)) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      refine (hloss j hj').trans ?_
      have h := ht j hj'
      rw [← mul_div_assoc, mul_one]
      field_simp
      linarith only [hscale j hj']
    _ ≤ (16*B*δ*L)*2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric R) (by positivity)
    _ = _ := by ring

/-- Testing with target separation at least δ/4 and the common
modulus upper bound forces the stated normalized risk. -/
theorem coefficient_of_affinity {B δ A W C : ℝ}
    (hB : 0 < B) (hd : 0 < δ) (hA : 7/8 ≤ A)
    (hW : 0 < W) (hW' : W ≤ 8/Real.sqrt B)
    (htest : δ/4*A ≤ 2*W*C) :
    7*δ*Real.sqrt B/512 ≤ C := by
  have hA' : 0 < A := by linarith
  have hc : 0 < C := pos_of_mul_pos_right
    ((show 0 < δ/4*A by positivity).trans_le htest) (by positivity)
  have hl := mul_le_mul_of_nonneg_left hA (show 0 ≤ δ/4 by positivity)
  have hu := mul_le_mul_of_nonneg_right hW' hc.le
  have mid : δ/4*(7/8) ≤ 2*(8/Real.sqrt B)*C := by
    linarith only [hl, htest, hu]
  field_simp at mid ⊢
  linarith

end ThresholdHC.Batches
