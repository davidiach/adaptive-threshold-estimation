import ThresholdHC.Universal.SeriesStep
import ThresholdHC.Universal.SeriesCoeff
import ThresholdHC.Universal.BalanceCall

/-!
# Scaled series identities

At any nonzero depth the finite signed sums give the survival, work,
and weighted-work quantities exactly. All five sums use the same
upper limit, including when n is even.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset Moments

private theorem D_pos {n j : ℕ} (hn : 0 < n) (hj : 2*j ≤ n) : 0 < D (1/(n:ℝ)) j := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : (j:ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
  unfold D
  field_simp
  linarith

private theorem scaled {n j : ℕ} (hn : 0 < n) (d : ℝ) (hj : 2*j ≤ n) :
    W n j * (-(d^2))^j = g 0 n * A (1/(n:ℝ)) ((n:ℝ)*d^2) j := by
  induction j with
  | zero => simp [A, W_first]
  | succ j ih =>
    have hj₀ : 2*j ≤ n := by omega
    have hD := D_pos hn hj₀
    apply mul_right_cancel₀ (show ((j:ℝ)+1)*D (1/(n:ℝ)) j ≠ 0 by positivity)
    rw [mul_assoc (g 0 n), ← mul_assoc (A _ _ _), A_step _ _ _ hD.ne']
    rw [← mul_assoc (g 0 n), ← mul_assoc (g 0 n), ← mul_assoc (g 0 n), ← ih hj₀]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [pow_succ]
    unfold I D
    push_cast
    field_simp
    linear_combination -2*(d^2)*(-(d^2))^j * W_next hj

private theorem prev {n j : ℕ} (hn : 0 < n) (d : ℝ) (hj : 2*j ≤ n) :
    W (n-1) j * (-(d^2))^j = g 0 n * Fterm (1/(n:ℝ)) ((n:ℝ)*d^2) j := by
  have hD := D_pos hn hj
  unfold Fterm
  rw [← mul_div_assoc, mul_left_comm (g 0 n), ← scaled hn d hj, eq_div_iff hD.ne']
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := W_right (n-1) j
  rw [Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at h
  unfold I D
  push_cast
  field_simp
  linear_combination -2 * (-(d^2))^j * h

private theorem diff {n j : ℕ} (hn : 0 < n) (d : ℝ) (hj : 2*j ≤ n) :
    (n:ℝ)*(W (n-1) j * (-(d^2))^j - W n j * (-(d^2))^j) =
      g 0 n * Hterm (1/(n:ℝ)) ((n:ℝ)*d^2) j := by
  rw [prev hn d hj, scaled hn d hj]
  have hD := D_pos hn hj
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold Fterm Hterm
  field_simp
  unfold I D
  push_cast
  field_simp
  ring

theorem G_sum {N : ℕ} (hN : 0 < N) (d : ℝ) :
    g (2*d) N = g 0 N * ∑ j ∈ range (N/2+1), Gterm (1/(N:ℝ)) ((N:ℝ)*d^2) j := by
  rw [g_sum d N (N/2) (by omega), mul_sum]
  apply sum_congr rfl
  intro j hj
  exact scaled hN d (by have := mem_range.mp hj; omega)

theorem F_sum {N : ℕ} (hN : 0 < N) (d : ℝ) :
    g (2*d) (N-1) = g 0 N * ∑ j ∈ range (N/2+1), Fterm (1/(N:ℝ)) ((N:ℝ)*d^2) j := by
  rw [g_sum d (N-1) (N/2) (by omega), mul_sum]
  apply sum_congr rfl
  intro j hj
  exact prev hN d (by have := mem_range.mp hj; omega)

theorem H_sum {N : ℕ} (hN : 0 < N) (d : ℝ) :
    (N:ℝ)*(g (2*d) (N-1)-g (2*d) N) =
      g 0 N * ∑ j ∈ range (N/2+1), Hterm (1/(N:ℝ)) ((N:ℝ)*d^2) j := by
  rw [g_sum d (N-1) (N/2) (by omega), g_sum d N (N/2) (by omega), ← sum_sub_distrib,
    mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  exact diff hN d (by have := mem_range.mp hj; omega)

theorem C_sum {N : ℕ} (hN : 0 < N) (d : ℝ) :
    cost (2*d) N =
      (N:ℝ) * g 0 N * ∑ j ∈ range (N/2+1), Cterm (1/(N:ℝ)) ((N:ℝ)*d^2) j := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : cost (2*d) N =
      ∑ i ∈ range N, ∑ j ∈ range (N/2+1), W i j * (-(d^2))^j :=
    sum_congr rfl fun i hi => g_sum d i _ (by have := mem_range.mp hi; omega)
  rw [he, sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul, cost_coeff]
  have h := scaled hN d (show 2*j ≤ N by have := mem_range.mp hj; omega)
  unfold Cterm I
  push_cast
  field_simp
  linear_combination (N-2*(j:ℝ):ℝ)*h

theorem J_sum {N : ℕ} (hN : 0 < N) (d : ℝ) :
    age (2*d) N =
      (N:ℝ)^2 * g 0 N * ∑ j ∈ range (N/2+1), Jterm (1/(N:ℝ)) ((N:ℝ)*d^2) j := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : age (2*d) N =
      ∑ i ∈ range N, ∑ j ∈ range (N/2+1), ((i:ℝ) * W i j) * (-(d^2))^j := by
    apply sum_congr rfl
    intro i hi
    rw [g_sum d i (N/2) (by have := mem_range.mp hi; omega), mul_sum]
    exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [he, sum_comm, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul, age_coeff]
  have h := scaled hN d (show 2*j ≤ N by have := mem_range.mp hj; omega)
  unfold Jterm Cterm I
  push_cast
  field_simp
  linear_combination (N-2*(j:ℝ):ℝ)*((N:ℝ)*(2*j+1:ℝ)+(2*j-1:ℝ))*h

end ThresholdHC.Universal.Series
end
