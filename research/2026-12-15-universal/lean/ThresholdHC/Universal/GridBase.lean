import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import ThresholdHC.Universal.GridPref
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common-factor identity for the packed sign test
-/

noncomputable section
namespace ThresholdHC.Universal.Series.Grid
open Finset

theorem ip_eq {t P y : ℝ} (he : P*t=2*y) (i : ℕ) : ip P y i = P * I t i := by
  unfold ip I
  linear_combination (i:ℝ) * he

theorem dp_eq {t P y : ℝ} (he : P*t=2*y) (i : ℕ) : dp P y i = P * D t i := by
  unfold dp D
  linear_combination ((i:ℝ)+1/2) * he

private theorem D_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (i : ℕ) (hi : i < 36) :
    0 < D t i := by
  have hh : (i:ℝ) ≤ 35 := by exact_mod_cast (show i ≤ 35 by omega)
  unfold D
  nlinarith only [ht.2, mul_le_mul_of_nonneg_right hh ht.1]

theorem den_pos {t P y B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (hp : 0 < P) (hb : 0 < B) (he : P*t=2*y) :
    0 < den P y B := by
  have hd : 0 < ∏ i ∈ range 36, dp P y i := by
    refine prod_pos fun i hi => ?_
    rw [dp_eq he]
    exact mul_pos hp (D_pos ht i (mem_range.mp hi))
  unfold den
  positivity

private theorem pref_eq {t P y : ℝ} (he : P*t=2*y) (X B : ℝ) (low : Bool)
    {j : ℕ} (hj : j < 36) :
    pref P y X B low j =
      (if low then 3*P-y else 3*P) * P^70 * (∏ i ∈ range (2*j), I t i) *
        (∏ i ∈ range (35-j), D t (j+1+i)) * X^(2*j) * B^(70-2*j) := by
  unfold pref
  simp only [ip_eq he, dp_eq he, prod_mul_distrib, prod_const, card_range]
  have hp : P^(35-j)*P^(2*j)*P^(35-j) = P^70 := by
    rw [← pow_add, ← pow_add, show 35-j+2*j+(35-j)=70 by omega]
  rw [← hp]
  ring

private theorem den_eq {t P y : ℝ} (he : P*t=2*y) (B : ℝ) {j : ℕ} (hj : j < 36) :
    den P y B = 3*P^74 * ((∏ i ∈ range j, D t i) * D t j *
      (∏ i ∈ range (35-j), D t (j+1+i))) * B^71 := by
  unfold den
  simp only [dp_eq he, prod_mul_distrib, prod_const, card_range]
  have hd : (∏ i ∈ range (j+1), D t i) * ∏ i ∈ range (35-j), D t (j+1+i) =
      ∏ i ∈ range 36, D t i := by
    rw [← prod_range_add (D t), show j+1+(35-j)=36 by omega]
  rw [prod_range_succ] at hd
  rw [hd]
  ring

private theorem chart {u X B : ℝ} (he : B*u=3*X) {j : ℕ} (hj : j < 36) :
    B * X^(2*j) * B^(70-2*j) * (-9)^j = B^71 * (-(u^2))^j := by
  calc
    _ = B^(71-2*j) * (-( (3*X)^2 ))^j := by
      rw [show 71-2*j=70-2*j+1 by omega, pow_succ,
        show -((3*X)^2) = (-9)*X^2 by ring, mul_pow, ← pow_mul]
      ring
    _ = _ := by
      rw [← he, mul_pow, ← mul_neg, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add,
        show 71-2*j+2*j=71 by omega]

theorem basis {t u P y X B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (he : P*t=2*y) (hx : B*u=3*X) (low : Bool) (H : ℝ) {j : ℕ} (hj : j < 36) :
    pref P y X B low j * B * P^3 * (H*(-9)^j / (j.factorial:ℝ)) =
    den P y B * (H * (if low then 1-t/6 else 1)) * (A t (u^2) j / D t j) := by
  have hh : (if low then 3*P-y else 3*P) = 3*P*(if low then 1-t/6 else 1) := by
    split
    · linear_combination (1/2)*he
    · ring
  have hd : (∏ i ∈ range j, D t i) ≠ 0 :=
    (prod_pos (fun i hi => D_pos ht i (lt_trans (mem_range.mp hi) hj))).ne'
  have hj' := (D_pos ht j hj).ne'
  rw [pref_eq he X B low hj, den_eq he B hj, hh]
  unfold A
  calc
    _ = 3*P^74 * (H * (if low then 1-t/6 else 1)) *
        (∏ i ∈ range (2*j), I t i) * (∏ i ∈ range (35-j), D t (j+1+i)) *
        (B * X^(2*j) * B^(70-2*j) * (-9)^j) / (j.factorial:ℝ) := by ring
    _ = _ := by
      rw [chart hx hj]
      field_simp

end ThresholdHC.Universal.Series.Grid
end
