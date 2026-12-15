import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing mean ages

An age law whose density relative to the tilted fair law is nonincreasing
has no larger mean. The pairwise inequality is linear in the new law,
so it also holds after mixing gaps.
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset

/-- Pairwise comparison for finite nonnegative weights. -/
theorem weighted_age {N : ℕ} {a b : ℕ → ℝ}
    (h : ∀ i j, i ≤ j → j < N → a j * b i ≤ a i * b j) :
    (∑ j ∈ range N, (j:ℝ)*a j) * (∑ i ∈ range N, b i) ≤
    (∑ j ∈ range N, (j:ℝ)*b j) * (∑ i ∈ range N, a i) := by
  let d (j i : ℕ) := (j:ℝ)*a j*b i - (j:ℝ)*b j*a i
  have pair : ∀ i j, i < N → j < N → d j i + d i j ≤ 0 := by
    intro i j hi hj
    unfold d
    rcases le_total i j with hij | hji
    · have hcast : (i:ℝ) ≤ j := by exact_mod_cast hij
      linarith only [mul_nonneg (sub_nonneg.mpr hcast) (sub_nonneg.mpr (h i j hij hj))]
    · have hcast : (j:ℝ) ≤ i := by exact_mod_cast hji
      linarith only [mul_nonneg (sub_nonneg.mpr hcast) (sub_nonneg.mpr (h j i hji hi))]
  have total : ∑ j ∈ range N, ∑ i ∈ range N, (d j i + d i j) ≤ 0 :=
    sum_nonpos fun j hj => sum_nonpos fun i hi => pair i j (mem_range.mp hi) (mem_range.mp hj)
  simp only [sum_add_distrib] at total
  have rev : (∑ j ∈ range N, ∑ i ∈ range N, d i j) =
      ∑ i ∈ range N, ∑ j ∈ range N, d i j := sum_comm
  rw [rev] at total
  have half : ∑ j ∈ range N, ∑ i ∈ range N, d j i ≤ 0 := by linarith
  simp only [d, sum_sub_distrib, ← mul_sum, ← sum_mul] at half
  exact sub_nonpos.mp half

theorem age_of_ratio {N : ℕ} {a b : ℕ → ℝ} {M : ℝ}
    (ha : 0 < ∑ j ∈ range N, a j) (hb : 0 < ∑ j ∈ range N, b j)
    (h : ∀ i j, i ≤ j → j < N → a j * b i ≤ a i * b j)
    (hM : (∑ j ∈ range N, (j:ℝ)*b j) / (∑ j ∈ range N, b j) ≤ M) :
    (∑ j ∈ range N, (j:ℝ)*a j) / (∑ j ∈ range N, a j) ≤ M :=
  le_trans ((div_le_div_iff₀ ha hb).mpr (weighted_age h)) hM

/-- The constants used after twelve blocks of the age contraction. -/
theorem renewal_constants {N k : ℝ} (hN : 79 ≤ N) (hk : 26-13/79 ≤ k) :
    1 + (0.363 + 0.685^12 + 1/N)/(k-2) ≤ 1.0163 ∧
    1/(k-3) ≤ 0.044 ∧ 24*N ≤ k*N-1-N := by
  have h : 1/N ≤ 1/(79:ℝ) := one_div_le_one_div_of_le (by norm_num) hN
  have hmul := mul_le_mul_of_nonneg_right hk (show 0 ≤ N by linarith)
  refine ⟨?_, ?_, by linarith⟩
  · rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith : 0 < k-2)]
    linarith
  · rw [div_le_iff₀ (by linarith : 0 < k-3)]
    linarith

end ThresholdHC.Tilt
end
