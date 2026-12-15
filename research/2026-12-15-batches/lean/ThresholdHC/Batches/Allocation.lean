import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Allocating buckets when levels have unequal costs

A level with priority c gets a fraction c / total of the budget before
rounding. Each bucket at that level costs n. Rounding up costs at most
one extra bucket per active level.
-/

noncomputable section
namespace ThresholdHC.Batches
open Finset

/-- S is a level's total priority before normalization, x the contribution
of one survivor, and H the normalized total on the other levels. The
survivor can be removed from both sums while keeping K unchanged. -/
theorem self_exclusion {x S H M s A n K : ℝ} (hx : 0 ≤ x) (hxs : x ≤ S)
    (hH : 0 ≤ H) (hS : 0 < S) (hM : 0 < M) (hs : 0 < s) (hA : 0 < A)
    (hn : 0 < n) (hK : 0 < K)
    (ha : A * (S/(M*s)) ≤ K*n*(H+S/(M*s))) :
    (S-x)/K ≤ n*M*s/A*(H+(S-x)/(M*s)) := by
  field_simp at ha ⊢
  apply le_of_mul_le_mul_left _ hS
  have he : 0 ≤ K*n*H*M*s*x := by positivity
  linarith only [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hxs), he]

/-- Number of buckets at one level after rounding its budget share up. -/
def bucketCount (A n c total : ℝ) : ℕ := ⌈A*c/(n*total)⌉₊

theorem bucketCount_pos {A n c total : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hc : 0 < c) (ht : 0 < total) : 0 < bucketCount A n c total :=
  Nat.one_le_ceil_iff.mpr (by positivity)

theorem bucketCount_alloc {A n c total : ℝ} (hn : 0 < n) (ht : 0 < total) :
    A*c ≤ (bucketCount A n c total : ℝ) * n * total := by
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos hn ht)).mp (Nat.le_ceil _)

theorem self_exclusion_of_ceil {x S H M s A n : ℝ} (hx : 0 ≤ x) (hxs : x ≤ S)
    (hH : 0 ≤ H) (hS : 0 < S) (hM : 0 < M) (hs : 0 < s) (hA : 0 < A)
    (hn : 0 < n) :
    (S-x)/(bucketCount A n (S/(M*s)) (H+S/(M*s)) : ℝ) ≤
      n*M*s/A*(H+(S-x)/(M*s)) := by
  have hc : 0 < S/(M*s) := by positivity
  have ht := add_pos_of_nonneg_of_pos hH hc
  exact self_exclusion hx hxs hH hS hM hs hA hn
    (by exact_mod_cast bucketCount_pos hA hn hc ht) (bucketCount_alloc hn ht)

/-- At one active level, the denominator uses all levels. The right
side omits the selected survivor from the normalized total. -/
theorem self_exclusion_at {ι : Type*} [DecidableEq ι] (L : Finset ι) (n c : ι → ℝ)
    {i : ι} (hi : i ∈ L) {x S M s A : ℝ} (hx : 0 ≤ x) (hxs : x ≤ S)
    (hS : 0 < S) (hM : 0 < M) (hs : 0 < s) (hA : 0 < A) (hn : 0 < n i)
    (hc : ∀ j ∈ L, 0 < c j) (he : c i = S/(M*s)) :
    (S-x)/(bucketCount A (n i) (c i) (∑ j ∈ L, c j) : ℝ) ≤
      n i*M*s/A*((∑ j ∈ L.erase i, c j)+(S-x)/(M*s)) := by
  have hh : 0 ≤ ∑ j ∈ L.erase i, c j :=
    sum_nonneg fun j hj => (hc j (mem_erase.mp hj).2).le
  rw [← sum_erase_add L c hi, he]
  exact self_exclusion_of_ceil hx hxs hh hS hM hs hA hn

/-- Total cost bound, including the case of no active levels. -/
theorem allocation_cost {ι : Type*} (L : Finset ι) (n c : ι → ℝ)
    {A : ℝ} (hA : 0 < A) (hn : ∀ i ∈ L, 0 < n i) (hc : ∀ i ∈ L, 0 < c i) :
    (∑ i ∈ L, (bucketCount A (n i) (c i) (∑ j ∈ L, c j) : ℝ) * n i) ≤
      A + ∑ i ∈ L, n i := by
  rcases L.eq_empty_or_nonempty with hL | hL
  · subst L
    simpa using hA.le
  let C := ∑ j ∈ L, c j
  have ht : 0 < C := sum_pos hc hL
  calc
    _ ≤ ∑ i ∈ L, (A * c i / C + n i) := by
      refine sum_le_sum fun i hi => ?_
      have hn' := hn i hi
      have hc' := hc i hi
      have he := Nat.ceil_lt_add_one (show 0 ≤ A * c i / (n i * C) by positivity)
      refine le_trans (mul_le_mul_of_nonneg_right he.le hn'.le) ?_
      apply le_of_eq
      field_simp
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
      exact mul_inv_cancel_right₀ ht.ne' A

end ThresholdHC.Batches
end
