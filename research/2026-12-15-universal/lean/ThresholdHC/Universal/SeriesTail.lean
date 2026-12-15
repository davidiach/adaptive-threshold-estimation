import ThresholdHC.Universal.SeriesStep
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Alternating sums with explicit finite cutoffs

Starting at index 35 each normalized coefficient decreases in absolute
value at least fourfold. A multiplier growing by at most a factor of four
at each step preserves the alternating enclosure. We use this both on
the raw series and on the series with an extra decreasing factor I.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

/-- Enclosure between the last odd and even truncations, respectively. -/
def Enclosed (N : ℕ) (f : ℕ → ℝ) : Prop :=
  (∑ j ∈ range 36, f j) ≤ (∑ j ∈ range (N/2+1), f j) ∧
  (∑ j ∈ range (N/2+1), f j) ≤ (∑ j ∈ range 35, f j)

def Geometric (N : ℕ) (f : ℕ → ℝ) : Prop :=
  (∀ j, 35 ≤ j → j ≤ N/2 → 0 ≤ (-1:ℝ)^j * f j) ∧
  ∀ j, 35 ≤ j → j < N/2 →
    4*((-1:ℝ)^(j+1) * f (j+1)) ≤ (-1:ℝ)^j * f j

def Slow (N : ℕ) (g : ℕ → ℝ) : Prop :=
  (∀ j, 35 ≤ j → j ≤ N/2 → 0 ≤ g j) ∧
  ∀ j, 35 ≤ j → j < N/2 → g (j+1) ≤ 4*g j

private theorem enclosure {N : ℕ} (hN : 72 ≤ N) (f : ℕ → ℝ)
    (hs : ∀ j, 35 ≤ j → j ≤ N/2 → 0 ≤ (-1:ℝ)^j * f j)
    (hf : ∀ j, 35 ≤ j → j < N/2 →
      (-1:ℝ)^(j+1) * f (j+1) ≤ (-1:ℝ)^j * f j) : Enclosed N f := by
  let R (j : ℕ) := (∑ i ∈ range (N/2+1), f i) - (∑ i ∈ range j, f i)
  have aux (j : ℕ) (hj : j ≤ N/2) (hl : 35 ≤ j) :
      0 ≤ (-1:ℝ)^j * R j ∧ (-1:ℝ)^j * R j ≤ (-1:ℝ)^j * f j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have he : R (N/2) = f (N/2) := by unfold R; rw [sum_range_succ, add_sub_cancel_left]
      rw [he]
      exact ⟨hs _ hl le_rfl, le_rfl⟩
    | of_succ j hj ih =>
      have he : R j = f j + R (j+1) := by
        unfold R
        rw [sum_range_succ _ j]
        ring
      rw [he]
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ := hf j hl hj
      rw [pow_succ] at h₁ h₂ h₃
      constructor <;> linarith only [h₁,h₂,h₃]
  have h := aux 35 (by omega) le_rfl
  norm_num only [show (-1:ℝ)^35 = -1 by norm_num] at h
  unfold R at h
  unfold Enclosed
  rw [show 36=35+1 by rfl, sum_range_succ _ 35]
  constructor <;> linarith only [h.1,h.2]

theorem Geometric.enclosed {N : ℕ} {f g : ℕ → ℝ} (hf : Geometric N f)
    (hN : 72 ≤ N) (hg : Slow N g) : Enclosed N (fun j => g j * f j) := by
  refine enclosure hN _ ?_ ?_
  · intro j hl hu
    rw [mul_left_comm]
    exact mul_nonneg (hg.1 _ hl hu) (hf.1 _ hl hu)
  intro j hl hu
  rw [mul_left_comm, mul_left_comm ((-1:ℝ)^j)]
  calc
    _ ≤ 4*g j * ((-1:ℝ)^(j+1) * f (j+1)) :=
      mul_le_mul_of_nonneg_right (hg.2 _ hl hu) (hf.1 _ (by omega) hu)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (hf.2 _ hl hu) (hg.1 _ hl hu.le)]

theorem Geometric.decreasing {N : ℕ} {f g : ℕ → ℝ} (hf : Geometric N f)
    (hg : ∀ j, j ≤ N/2 → 0 ≤ g j) (ha : ∀ j, j < N/2 → g (j+1) ≤ g j) :
    Geometric N (fun j => g j * f j) := by
  constructor
  · intro j hl hu
    rw [mul_left_comm]
    exact mul_nonneg (hg _ hu) (hf.1 _ hl hu)
  intro j hl hu
  have hh := mul_le_mul_of_nonneg_right (ha _ hu) (hf.1 (j+1) (by omega) hu)
  linarith only [hh, mul_le_mul_of_nonneg_left (hf.2 _ hl hu) (hg _ hu.le)]

variable {N : ℕ} (hN : 72 ≤ N)

include hN in
theorem I_nonneg_of_le {i : ℕ} (hi : i ≤ N) : 0 ≤ I (1/(N:ℝ)) i := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [I, ← mul_div_assoc, mul_one]
  exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hi))

include hN in
theorem D_bounds {j : ℕ} (hj : j ≤ N/2) :
    1/3 ≤ D (1/(N:ℝ)) j ∧ D (1/(N:ℝ)) j ≤ 1 := by
  have hn : (72:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have hj' : 2*(j:ℝ) ≤ N := by exact_mod_cast (show 2*j ≤ N by omega)
  unfold D
  rw [← mul_div_assoc, mul_one]
  constructor
  · have hh : ((j:ℝ)+1/2)/N ≤ 2/3 := (div_le_iff₀ hn').mpr (by linarith)
    linarith
  · exact sub_le_self _ (by positivity)

include hN in
theorem D_pos {j : ℕ} (hj : j ≤ N/2) : 0 < D (1/(N:ℝ)) j :=
  lt_of_lt_of_le (by norm_num) (D_bounds hN hj).1

include hN in
theorem A_geom {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 9) :
    Geometric N (A (1/(N:ℝ)) y) := by
  let t := 1/(N:ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have hs (j : ℕ) (hj : j ≤ N/2) : 0 ≤ (-1:ℝ)^j*A t y j := by
    have hu : 0 ≤ ∏ i ∈ range (2*j), I t i := by
      exact prod_nonneg fun i hi => I_nonneg_of_le hN (by have := mem_range.mp hi; omega)
    have hv : 0 ≤ ∏ i ∈ range j, D t i := by
      exact prod_nonneg fun i hi => (D_pos hN (by have := mem_range.mp hi; omega)).le
    rw [A, ← mul_div_assoc, ← mul_assoc, ← mul_div_assoc, ← mul_pow, neg_mul_neg, one_mul]
    exact div_nonneg (mul_nonneg (div_nonneg (pow_nonneg hy.1 _) (by positivity)) hu) hv
  refine ⟨fun j _ hj => hs j hj, ?_⟩
  intro j hl hu
  have hD : 0 < D t j := D_pos hN hu.le
  have hm : 0 ≤ I t (2*j) := I_nonneg_of_le hN (by omega)
  have hm' : I t (2*j) ≤ 1 := sub_le_self _ (by positivity)
  have hn : 0 ≤ I t (2*j+1) := I_nonneg_of_le hN (by omega)
  have hn' : I t (2*j+1) ≤ D t j := by
    unfold I D
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ ht
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp := mul_nonneg (hs j hu.le) hy.1
  have hq := mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp hm') hn
  have hr := mul_le_mul_of_nonneg_left hn' hp
  have hh : 4*y ≤ (j:ℝ)+1 := by
    have : (35:ℝ) ≤ j := by exact_mod_cast hl
    linarith [hy.2]
  have hw := mul_le_mul_of_nonneg_left hh (mul_nonneg (hs j hu.le) hD.le)
  have he := congrArg (fun z : ℝ => (-1:ℝ)^j*z) (A_step t y j hD.ne')
  change 4*((-1:ℝ)^(j+1)*A t y (j+1)) ≤ (-1:ℝ)^j*A t y j
  apply le_of_mul_le_mul_right _ (mul_pos (show (0:ℝ) < j+1 by positivity) hD)
  rw [pow_succ]
  linarith only [hq, hr, hw, he]

end ThresholdHC.Universal.Series
end
