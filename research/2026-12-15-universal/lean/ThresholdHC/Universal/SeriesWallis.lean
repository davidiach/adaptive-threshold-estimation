import ThresholdHC.Universal.BalanceRatio
import Mathlib.Analysis.Real.Sqrt

/-!
# Two-sided bounds on the scaled fair survival

Two rational envelopes move monotonically in opposite directions from
depth 32 onward. They give the required constants with no asymptotic
input and no large central binomial coefficient computation.
-/

noncomputable section
namespace ThresholdHC.Universal.Series

private def b : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n+1:ℝ)/(2*n+2:ℝ) * b n

private theorem fair (n : ℕ) : (2*n+2:ℝ)*g 0 (n+1) = (2*n+1:ℝ)*g 0 n := by
  have h := g_next 0 n
  linear_combination 2*h

private theorem b_eq (n : ℕ) : g 0 n = b n := by
  induction n with
  | zero => simp [g_zero,b]
  | succ n ih =>
    rw [b, ← ih, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, fair]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem base :
    0.56418^2 ≤ (32+1/4)*g 0 32^2 ∧
    (32+1/4+1/(32*32))*g 0 32^2 ≤ 0.5642^2 := by
  rw [b_eq]
  norm_num [b]

private theorem lower_step (n : ℕ) :
    (n+1/4:ℝ)*g 0 n^2 ≤ (n+1+1/4:ℝ)*g 0 (n+1)^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*n+2:ℝ)^2 by positivity)
  have he : ((2*n+2:ℝ)*g 0 (n+1))^2 = ((2*n+1:ℝ)*g 0 n)^2 :=
    congrArg (·^2) (fair n)
  linear_combination -(n+1+1/4:ℝ)*he + (1/4)*sq_nonneg (g 0 n)

private theorem upper_step {n : ℕ} (hn : 0 < n) :
    (n+1+1/4+1/(32*(n+1)):ℝ)*g 0 (n+1)^2 ≤ (n+1/4+1/(32*n):ℝ)*g 0 n^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : ((2*n+2:ℝ)*g 0 (n+1))^2 = ((2*n+1:ℝ)*g 0 n)^2 :=
    congrArg (·^2) (fair n)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*n+2:ℝ)^2 by positivity)
  calc
    _ = (2*n+2:ℝ)^2 * ((n+1/4+1/(32*n):ℝ)*g 0 n^2) -
          (3*n+4:ℝ)/(32*n*(n+1))*g 0 n^2 := by
      field_simp
      linear_combination 4*((32*(n+1:ℝ)*(n+1+1/4:ℝ)+1)*(n:ℝ))*he
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem envelopes {n : ℕ} (hn : 32 ≤ n) :
    0.56418^2 ≤ (n+1/4:ℝ)*g 0 n^2 ∧
    (n+1/4+1/(32*n):ℝ)*g 0 n^2 ≤ 0.5642^2 := by
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    push_cast
    exact ⟨ih.1.trans (lower_step n), (upper_step (show 0 < n by omega)).trans ih.2⟩

private theorem scale {n : ℕ} (hn : 1 ≤ n) :
    (n+1/4:ℝ)*(1-(1/(n:ℝ))/6)^2 ≤ (n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  field_simp
  nlinarith

theorem wallis {N : ℕ} (hN : 72 ≤ N) :
    0.56418 * (1-(1/(N:ℝ))/6) ≤ Real.sqrt (N:ℝ) * g 0 N ∧
    Real.sqrt (N:ℝ) * g 0 N ≤ 0.5642 := by
  have hn : 1 ≤ N := by omega
  have hn' : 0 < (N:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := envelopes (show 32 ≤ N by omega)
  have hg := g_pos (r:=0) (by norm_num) N
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le]
    apply (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (scale hn) (sq_nonneg _)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hn'.le]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hu
    linarith only [show (0:ℝ) < 1/(32*N) by positivity]

end ThresholdHC.Universal.Series
end
