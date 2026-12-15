import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stationary age for the tilted fair walk

The central binomial recurrence determines the first two moments
under the original survival weights. Affine bounds on the tilt then
give a bound for the new mean, uniformly over positive cap depths.
-/

namespace ThresholdHC.Tilt
open Finset

/-- Fair survival weight after j draws, before forcing a stop at N. -/
noncomputable def fairTilt (b : ℕ → ℝ) (N j : ℕ) : ℝ :=
  b j * (1 + ((j:ℝ) + (j:ℝ)^2 / (2*(j:ℝ)-1)) / (4*(N:ℝ)))

private theorem correction (j : ℕ) :
    (j:ℝ)/2 ≤ (j:ℝ)^2/(2*(j:ℝ)-1) ∧ (j:ℝ)^2/(2*(j:ℝ)-1) ≤ (j:ℝ)/2+1/2 := by
  by_cases hj : j = 0
  · subst j
    norm_num
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have h : 0 < 2*(j:ℝ)-1 := by linarith
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem fairTilt_bounds {b : ℕ → ℝ} {N j : ℕ} (hN : 0 < N) (hb : 0 ≤ b j) :
    (8*(N:ℝ)+3*j)*b j ≤ 8*N*fairTilt b N j ∧
    8*N*fairTilt b N j ≤ (8*(N:ℝ)+3*j+1)*b j := by
  have h : (0:ℝ) < N := by exact_mod_cast hN
  have he : 8*(N:ℝ)*fairTilt b N j =
      (8*(N:ℝ)+2*j+2*((j:ℝ)^2/(2*(j:ℝ)-1)))*b j := by
    unfold fairTilt
    field_simp
    ring
  rw [he]
  obtain ⟨hl,hu⟩ := correction j
  constructor <;> apply mul_le_mul_of_nonneg_right _ hb <;> linarith

theorem fairTilt_pos {b : ℕ → ℝ} {N j : ℕ} (hN : 0 < N) (hb : 0 < b j) :
    0 < fairTilt b N j := by
  have h := (fairTilt_bounds hN hb.le).1
  exact pos_of_mul_pos_right
    ((show 0 < (8*(N:ℝ)+3*j)*b j by positivity).trans_le h) (by positivity)

theorem fairTilt_sum_pos {b : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hb : ∀ j < N, 0 ≤ b j) (hB : 0 < ∑ j ∈ range N, b j) :
    0 < ∑ j ∈ range N, fairTilt b N j := by
  refine hB.trans_le (sum_le_sum ?_)
  intro j hj
  have hp := hb j (mem_range.mp hj)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*N by positivity)
  refine le_trans ?_ (fairTilt_bounds hN hp).1
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp

/-- The fair recurrence gives all three unnormalized sums. -/
private theorem raw_moments (b : ℕ → ℝ)
    (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j) (N : ℕ) :
    (∑ j ∈ range N, b j) = 2*(N:ℝ)*b N ∧
    (∑ j ∈ range N, (j:ℝ)*b j) = ((N:ℝ)-1)/3 * (2*(N:ℝ)*b N) ∧
    (∑ j ∈ range N, (j:ℝ)^2*b j) =
      ((N:ℝ)-1)*(3*(N:ℝ)-1)/15 * (2*(N:ℝ)*b N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [sum_range_succ, ih.1, ih.2.1, ih.2.2, Nat.cast_succ,
      show 2*((N:ℝ)+1) = 2*(N:ℝ)+2 by ring, hrec]
    constructor
    · ring
    constructor <;> ring

/-- Mean and second moment under the original fair survival law. -/
theorem fair_moments {b : ℕ → ℝ} {N : ℕ} (hB : 0 < ∑ j ∈ range N, b j)
    (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j) :
    (∑ j ∈ range N, (j:ℝ)*b j) / (∑ j ∈ range N, b j) = ((N:ℝ)-1)/3 ∧
    (∑ j ∈ range N, (j:ℝ)^2*b j) / (∑ j ∈ range N, b j) = ((N:ℝ)-1)*(3*(N:ℝ)-1)/15 := by
  obtain ⟨e,h₁,h₂⟩ := raw_moments b hrec N
  rw [div_eq_iff hB.ne', div_eq_iff hB.ne', e]
  exact ⟨h₁,h₂⟩

/-- Unnormalized stationary age bound. Multiplication by 8N converts
the tilt bounds into polynomials in the first two moments. -/
theorem fair_age_mul {b : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hb : ∀ j < N, 0 ≤ b j) (hB : 0 < ∑ j ∈ range N, b j)
    (h1 : (∑ j ∈ range N, (j:ℝ)*b j) / (∑ j ∈ range N, b j) = ((N:ℝ)-1)/3)
    (h2 : (∑ j ∈ range N, (j:ℝ)^2*b j) / (∑ j ∈ range N, b j) =
      ((N:ℝ)-1)*(3*(N:ℝ)-1)/15) :
    (∑ j ∈ range N, (j:ℝ)*fairTilt b N j) ≤ 0.363*N*(∑ j ∈ range N, fairTilt b N j) := by
  have hl : 8*(N:ℝ)*(∑ j ∈ range N, b j) + 3*(∑ j ∈ range N, (j:ℝ)*b j) ≤
      8*(N:ℝ)*(∑ j ∈ range N, fairTilt b N j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro j hj
    linarith only [(fairTilt_bounds hN (hb j (mem_range.mp hj))).1]
  have hu : 8*(N:ℝ)*(∑ j ∈ range N, (j:ℝ)*fairTilt b N j) ≤
      (8*(N:ℝ)+1)*(∑ j ∈ range N, (j:ℝ)*b j) + 3*(∑ j ∈ range N, (j:ℝ)^2*b j) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    linarith only [mul_le_mul_of_nonneg_left
      (fairTilt_bounds hN (hb j (mem_range.mp hj))).2 (Nat.cast_nonneg (α := ℝ) j)]
  rw [(div_eq_iff hB.ne').mp h1] at hl hu
  rw [(div_eq_iff hB.ne').mp h2] at hu
  have h : (8*(N:ℝ)+1)*(((N:ℝ)-1)/3) + 3*(((N:ℝ)-1)*(3*(N:ℝ)-1)/15) ≤
      0.363*N*(8*(N:ℝ)+3*(((N:ℝ)-1)/3)) := by
    linarith only [sq_nonneg (N:ℝ), Nat.cast_nonneg (α := ℝ) N]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8*N by positivity)
  linarith only [hu, mul_le_mul_of_nonneg_right h hB.le,
    mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ 0.363*N by positivity)]

/-- The fair tilted stationary mean is at most 36.3% of the cap. -/
theorem fair_age {b : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hb : ∀ j < N, 0 ≤ b j) (hB : 0 < ∑ j ∈ range N, b j)
    (h1 : (∑ j ∈ range N, (j:ℝ)*b j) / (∑ j ∈ range N, b j) = ((N:ℝ)-1)/3)
    (h2 : (∑ j ∈ range N, (j:ℝ)^2*b j) / (∑ j ∈ range N, b j) =
      ((N:ℝ)-1)*(3*(N:ℝ)-1)/15) :
    (∑ j ∈ range N, (j:ℝ)*fairTilt b N j) / (∑ j ∈ range N, fairTilt b N j) ≤ 0.363*N :=
  (div_le_iff₀ (fairTilt_sum_pos hN hb hB)).mpr (fair_age_mul hN hb hB h1 h2)

end ThresholdHC.Tilt
