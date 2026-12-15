import ThresholdHC.Universal.BalanceRegular
import Mathlib.Tactic.FieldSimp

/-!
# Exact coefficient formula for survival

The coefficient of (-d²)^j is the fair survival probability at n-j
times choose(n-j,j). Two shifts derive its recurrence directly.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

def W (n j : ℕ) := g 0 (n-j) * ((n-j).choose j:ℝ)

theorem W_zero {n j : ℕ} (h : n < 2*j) : W n j = 0 := by
  simp [W, Nat.choose_eq_zero_of_lt (show n-j < j by omega)]

theorem W_first (n : ℕ) : W n 0 = g 0 n := by simp [W]

private theorem fair (n : ℕ) : (n+1:ℝ)*g 0 (n+1) = (n+1/2:ℝ)*g 0 n := by
  simpa using g_next 0 n

theorem W_right (n j : ℕ) : (n+1-2*(j:ℝ):ℝ)*W (n+1) j =
    (n-j+1/2:ℝ)*W n j := by
  by_cases hj : n < j
  · rw [W_zero (show n < 2*j by omega)]
    by_cases h : n+1 < 2*j
    · rw [W_zero h]; ring
    · have he : n+1 = 2*j := by omega
      have hh : (n+1:ℝ) = 2*(j:ℝ) := by exact_mod_cast he
      rw [hh]; ring
  have hjn : j ≤ n := le_of_not_gt hj
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (n-j) j)
  by_cases h : n+1 < 2*j
  · rw [W_zero h, W_zero (show n < 2*j by omega)]; ring
  simp only [Nat.cast_mul, Nat.cast_sub (show j ≤ n-j+1 by omega),
    Nat.cast_add, Nat.cast_one, Nat.cast_sub hjn] at hc
  have hb := fair (n-j)
  rw [Nat.cast_sub hjn] at hb
  unfold W
  rw [show n+1-j=n-j+1 by omega]
  linear_combination -g 0 (n-j+1)*hc + ((n-j).choose j:ℝ)*hb

theorem W_diag (n j : ℕ) : (j+1:ℝ)*W (n+2) (j+1) = (n-j+1/2:ℝ)*W n j := by
  by_cases h : n < 2*j
  · rw [W_zero (show n+2 < 2*(j+1) by omega), W_zero h]; ring
  have hjn : j ≤ n := by omega
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq (n-j) j)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hjn] at hc
  have hb := fair (n-j)
  rw [Nat.cast_sub hjn] at hb
  unfold W
  rw [show n+2-(j+1)=n-j+1 by omega]
  linear_combination -g 0 (n-j+1)*hc + ((n-j).choose j:ℝ)*hb

theorem W_rec (n j : ℕ) :
    (n+2:ℝ)*W (n+2) (j+1) =
      (n+3/2:ℝ)*W (n+1) (j+1) + (n+1:ℝ)*W n j := by
  by_cases h : n < 2*j
  · rw [W_zero (show n+2 < 2*(j+1) by omega), W_zero (show n+1 < 2*(j+1) by omega),
      W_zero h]; ring
  have he : (0:ℝ) < n-(j:ℝ)+1/2 := by
    have hh : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    linarith
  apply mul_left_cancel₀ he.ne'
  have hr := W_right (n+1) (j+1)
  push_cast at hr
  linear_combination (n+3/2:ℝ) * hr + (n+1:ℝ) * W_diag n j

theorem W_next {n j : ℕ} (hj : 2*(j+1) ≤ n) :
    (j+1:ℝ)*(n-j-1/2:ℝ)*W n (j+1) = (n-2*(j:ℝ):ℝ)*(n-2*j-1:ℝ)*W n j := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2, by omega⟩
  have h₁ := W_right (k+1) j
  have h₂ := W_right k j
  have h₃ := W_diag k j
  push_cast at h₁ ⊢
  linear_combination (k+3/2-(j:ℝ):ℝ) * h₃ - (k+3/2-(j:ℝ):ℝ) * h₂ -
    (k+1-2*(j:ℝ):ℝ) * h₁

theorem g_sum (d : ℝ) (n L : ℕ) (hn : n < 2*(L+1)) :
    g (2*d) n = ∑ j ∈ range (L+1), W n j * (-(d^2))^j := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [sum_range_succ']
    have hw (i : ℕ) : W 0 (i+1) = 0 := W_zero (by omega)
    simp [hw, W_first, g_zero]
  | one =>
    rw [sum_range_succ']
    have hw (i : ℕ) : W 1 (i+1) = 0 := W_zero (by omega)
    simp [hw, W_first, g_one]
  | more n h₀ h₁ =>
    apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
    have h₀' := h₀ (by omega)
    rw [sum_range_succ, W_zero (show n < 2*L by omega), zero_mul, add_zero] at h₀'
    rw [g_two_step, h₀', h₁ (by omega), sum_range_succ', sum_range_succ' (n:=L)
      (f:=fun i => W (n+2) i * (-(d^2))^i)]
    rw [mul_add, mul_add, add_sub_right_comm]
    have hb := fair (n+1)
    push_cast at hb
    congr 1
    · rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [pow_succ]
      linear_combination (d^2)^1 * (-(d^2))^i * W_rec n i
    · rw [W_first,W_first,pow_zero]
      linear_combination -hb

private def C (n j : ℕ) := 2*(n-2*(j:ℝ):ℝ)*W n j/(2*j+1:ℝ)
private def J (n j : ℕ) :=
  ((n:ℝ)*(2*j+1:ℝ)+(2*j-1:ℝ))/(2*j+3:ℝ)* C n j

private theorem C_step (n j : ℕ) : C (n+1) j = C n j + W n j := by
  unfold C
  push_cast
  field_simp
  linear_combination 2 * W_right n j

private theorem J_step (n j : ℕ) : J (n+1) j = J n j + (n:ℝ)*W n j := by
  unfold J
  rw [C_step]
  unfold C
  push_cast
  field_simp
  ring

private theorem C_zero (j : ℕ) : C 0 j = 0 := by
  cases j with
  | zero => simp [C]
  | succ j => simp [C, W_zero (show 0 < 2*(j+1) by omega)]

theorem cost_coeff (n j : ℕ) :
    ∑ i ∈ range n, W i j = 2*(n-2*(j:ℝ):ℝ)*W n j/(2*j+1:ℝ) := by
  change _ = C n j
  induction n with
  | zero => simp [C_zero]
  | succ n ih => rw [sum_range_succ, ih, C_step]

theorem age_coeff (n j : ℕ) :
    ∑ i ∈ range n, (i:ℝ)*W i j =
      ((n:ℝ)*(2*j+1:ℝ)+(2*j-1:ℝ))/(2*j+3:ℝ) * (2*(n-2*(j:ℝ):ℝ)*W n j/(2*j+1:ℝ)) := by
  change _ = J n j
  induction n with
  | zero => simp [J, C_zero]
  | succ n ih => rw [sum_range_succ, ih, J_step]

end ThresholdHC.Universal.Series
end
