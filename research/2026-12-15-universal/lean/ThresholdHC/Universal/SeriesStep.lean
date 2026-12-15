import ThresholdHC.Universal.SeriesDefs
import Mathlib.Tactic.Ring

/-!
# Consecutive normalized series coefficients
-/

namespace ThresholdHC.Universal.Series
open Finset

theorem A_step (t y : ℝ) (j : ℕ) (hD : D t j ≠ 0) :
    A t y (j+1) * ((j:ℝ)+1) * D t j = A t y j * (-y) * I t (2*j) * I t (2*j+1) := by
  unfold A
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
    show 2*(j+1) = 2*j+1+1 by omega, prod_range_succ _ (2*j+1), prod_range_succ _ (2*j),
    prod_range_succ _ j]
  have h : (j:ℝ)+1 ≠ 0 := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (-y)^j * (j.factorial:ℝ)⁻¹ * (∏ i ∈ range (2*j), I t i) *
        (∏ i ∈ range j, D t i)⁻¹ * (-y) * I t (2*j) * I t (2*j+1) *
        (((j:ℝ)+1)⁻¹ * ((j:ℝ)+1)) * ((D t j)⁻¹ * D t j) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h, inv_mul_cancel₀ hD, mul_one, mul_one]

end ThresholdHC.Universal.Series
