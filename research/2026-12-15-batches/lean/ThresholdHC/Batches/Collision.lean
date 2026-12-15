import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resampling a nonempty bucket

Condition on the survivors, their weights and their scores. A single
survivor is drawn with probability proportional to weight times priority.
Inverse probability weighting preserves the total in expectation. The
conditional variance is an exact sum of squares over ordered distinct
pairs, so a singleton bucket has no variance.
-/

noncomputable section
namespace ThresholdHC.Batches
open Finset

/-- A nonempty bucket of surviving indices. Only values on s matter. -/
structure Bucket (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  g : ι → ℝ
  ne : s.Nonempty
  hw : ∀ i ∈ s, 0 < w i
  hg : ∀ i ∈ s, 0 < g i

namespace Bucket
variable {ι : Type*} (B : Bucket ι)

def mass : ℝ := ∑ i ∈ B.s, B.w i * B.g i

def prob (i : ι) : ℝ := B.w i * B.g i / B.mass

def total (F : ι → ℝ) : ℝ := ∑ i ∈ B.s, B.w i * F i

/-- Value reported if index i is selected. -/
def output (F : ι → ℝ) (i : ι) : ℝ := B.w i * F i / B.prob i

def variance (F : ι → ℝ) : ℝ :=
  ∑ i ∈ B.s, B.prob i * (B.output F i - B.total F)^2

theorem mass_pos : 0 < B.mass :=
  sum_pos (fun i hi => mul_pos (B.hw i hi) (B.hg i hi)) B.ne

theorem prob_pos {i : ι} (hi : i ∈ B.s) : 0 < B.prob i :=
  div_pos (mul_pos (B.hw i hi) (B.hg i hi)) B.mass_pos

theorem prob_sum : ∑ i ∈ B.s, B.prob i = 1 := by
  unfold prob
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ B.mass_pos.ne'

theorem unbiased (F : ι → ℝ) :
    ∑ i ∈ B.s, B.prob i * B.output F i = B.total F := by
  refine sum_congr rfl fun i hi => ?_
  exact mul_div_cancel₀ _ (B.prob_pos hi).ne'

variable [DecidableEq ι]

/-- Weight of index i after choosing k. -/
def newWeight (k i : ι) : ℝ := if k = i then B.w i / B.prob i else 0

theorem newWeight_nonneg {k : ι} (hk : k ∈ B.s) (i : ι) :
    0 ≤ B.newWeight k i := by
  by_cases h : k = i
  · subst i
    simpa [newWeight] using (div_pos (B.hw k hk) (B.prob_pos hk)).le
  · simp [newWeight, h]

theorem output_eq (F : ι → ℝ) {k : ι} (hk : k ∈ B.s) :
    B.output F k = ∑ i ∈ B.s, B.newWeight k i * F i := by
  simp only [newWeight, ite_mul, zero_mul, sum_ite_eq B.s k, ite_eq_left hk, output]
  ring

theorem newWeight_mean {i : ι} (hi : i ∈ B.s) :
    ∑ k ∈ B.s, B.prob k * B.newWeight k i = B.w i := by
  simp only [newWeight, mul_ite, mul_zero, sum_ite_eq' B.s i, ite_eq_left hi]
  exact mul_div_cancel₀ _ (B.prob_pos hi).ne'

theorem newWeight_cross_eq_zero {i j : ι} (hij : i ≠ j) :
    ∑ k ∈ B.s, B.prob k * B.newWeight k i * B.newWeight k j = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · simp [newWeight, hk, hij]
  · simp [newWeight, hk]

theorem newWeight_cross {i j : ι} (hi : i ∈ B.s) (hj : j ∈ B.s) (hij : i ≠ j) :
    ∑ k ∈ B.s, B.prob k * B.newWeight k i * B.newWeight k j ≤ B.w i * B.w j := by
  rw [B.newWeight_cross_eq_zero hij]
  exact (mul_pos (B.hw i hi) (B.hw j hj)).le

omit [DecidableEq ι] in
private theorem twice_variance (F : ι → ℝ) :
    2 * B.variance F =
      ∑ i ∈ B.s, ∑ j ∈ B.s, B.prob i * B.prob j * (B.output F i - B.output F j)^2 := by
  let p := B.prob
  let X := B.output F
  have hp : ∑ i ∈ B.s, p i = 1 := B.prob_sum
  have hx : ∑ i ∈ B.s, p i * X i = B.total F := B.unbiased F
  have hv : B.variance F = (∑ i ∈ B.s, p i * X i ^ 2) - B.total F ^ 2 := by
    calc
      _ = ∑ i ∈ B.s, (p i * X i ^ 2 - p i * X i * (2 * B.total F)
          + p i * B.total F ^ 2) := by
            refine sum_congr rfl fun i _ => ?_
            unfold p X
            ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hx, hp]
        ring
  rw [hv]
  symm
  calc
    _ = ∑ i ∈ B.s, ∑ j ∈ B.s, (p i * X i ^ 2 * p j + p i * (p j * X j ^ 2)
        - (2 * (p i * X i)) * (p j * X j)) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          unfold p X
          ring
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hp, hx]
      ring

theorem variance_eq (F : ι → ℝ) :
    B.variance F = (∑ i ∈ B.s, ∑ j ∈ B.s.erase i,
      B.w i * B.g i * (B.w j * B.g j) * (F i / B.g i - F j / B.g j)^2) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_comm, B.twice_variance]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_erase B.s (a := i) (f := fun j =>
    B.w i * B.g i * (B.w j * B.g j) * (F i / B.g i - F j / B.g j)^2) (by simp)]
  refine sum_congr rfl fun j hj => ?_
  have h₁ := B.hw i hi
  have h₂ := B.hw j hj
  have h₃ := B.hg i hi
  have h₄ := B.hg j hj
  have h₅ := B.mass_pos
  unfold output prob
  field_simp

private theorem swap_distinct (f : ι → ι → ℝ) :
    (∑ i ∈ B.s, ∑ j ∈ B.s.erase i, f j i) =
      ∑ i ∈ B.s, ∑ j ∈ B.s.erase i, f i j := by
  have he (f : ι → ι → ℝ) :
      (∑ i ∈ B.s, ∑ j ∈ B.s.erase i, f i j) =
        (∑ i ∈ B.s, ∑ j ∈ B.s, f i j) - ∑ i ∈ B.s, f i i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    exact eq_sub_of_add_eq (sum_erase_add B.s (f i) hi)
  rw [he (fun i j => f j i), he f, sum_comm]

/-- The diagonal bound counts ordered pairs. The factor two also
covers scores of opposite signs, without assuming any cancellation. -/
theorem variance_le (F : ι → ℝ) :
    B.variance F ≤ 2 * ∑ i ∈ B.s, ∑ j ∈ B.s.erase i,
      B.w i * B.w j * F i ^ 2 * B.g j / B.g i := by
  let d := fun i j => B.w i * B.w j * F i ^ 2 * B.g j / B.g i
  rw [B.variance_eq]
  calc
    _ ≤ (∑ i ∈ B.s, ∑ j ∈ B.s.erase i, (2 * d i j + 2 * d j i)) / 2 := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun i hi =>
        sum_le_sum fun j hj => ?_) (by norm_num)
      have hj' := (mem_erase.mp hj).2
      have h₁ := B.hw i hi
      have h₂ := B.hw j hj'
      have h₃ := B.hg i hi
      have h₄ := B.hg j hj'
      have hh (u v : ℝ) : (u-v)^2 ≤ 2*u^2+2*v^2 := by
        linarith only [sq_nonneg (u+v)]
      refine le_trans (mul_le_mul_of_nonneg_left (hh _ _) (by positivity)) ?_
      unfold d
      apply le_of_eq
      field_simp
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [B.swap_distinct d]
      unfold d
      ring

end Bucket
end ThresholdHC.Batches
end
