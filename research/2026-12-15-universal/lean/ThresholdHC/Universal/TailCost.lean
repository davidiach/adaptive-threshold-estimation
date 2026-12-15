import ThresholdHC.Universal.BalanceRatio
import ThresholdHC.Universal.BalanceCall
import ThresholdHC.Universal.RenewalAge
import Mathlib.Analysis.Complex.Exponential

/-!
# Finite bounds on truncated balance moments

The self-convolution of the survival probabilities has a simple
second-order recurrence. Comparing triangular and square sums yields
the two bounds on the cost, without an infinite generating function.
-/
namespace ThresholdHC.Universal.Tail
noncomputable section
open Finset Moments

private def A (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), g (2*d) i * g (2*d) (n-i)

private theorem symm (d : ℝ) (n : ℕ) :
    2 * (∑ i ∈ range (n+1), (i:ℝ) * g (2*d) i * g (2*d) (n-i)) = n * A d n := by
  let f := fun i : ℕ => (i:ℝ) * g (2*d) i * g (2*d) (n-i)
  rw [two_mul]
  change (∑ i ∈ range (n+1), f i) + (∑ i ∈ range (n+1), f i) = _
  conv => lhs; lhs; rw [← sum_range_reflect f]
  rw [← sum_add_distrib, A, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  simp only [f, show n+1-1-i=n-i by omega, show n-(n-i)=i by omega,
    Nat.cast_sub (show i ≤ n by omega)]
  ring

private theorem next (d : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * g (2*d) (n+1) =
      (n+1/2:ℝ)*g (2*d) n - n*d^2*g (2*d) (n-1) := by
  cases n with
  | zero => norm_num [g_zero,g_one]
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
    linear_combination g_two_step (2*d) n

private theorem A_rec (d : ℝ) (n : ℕ) :
    A d (n+2) = A d (n+1) - d^2 * A d n := by
  have he := symm d (n+2)
  rw [sum_range_succ'] at he
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Nat.succ_sub_succ_eq_sub, next, sub_mul, sum_sub_distrib] at he
  have first : 2 * (∑ i ∈ range (n+2), ((i:ℝ)+1/2)*g (2*d) i*g (2*d) (n+1-i)) =
      (n+2:ℝ)*A d (n+1) := by
    have hh := symm d (n+1)
    push_cast at hh
    simp only [add_mul, mul_assoc (1/2:ℝ), sum_add_distrib, ← mul_sum (a := (1/2:ℝ))]
    unfold A at *
    linarith only [hh]
  have second : 2 * (∑ i ∈ range (n+2), (i:ℝ)*d^2*g (2*d) (i-1)*g (2*d) (n+1-i)) =
      d^2*(n+2:ℝ)*A d n := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub]
    simp only [add_mul, sum_add_distrib, one_mul]
    simp_rw [show ∀ x y z : ℝ, x*d^2*y*z=d^2*(x*y*z) by intros; ring,
      mul_assoc (d^2), ← mul_sum]
    have hh := symm d n
    unfold A at *
    linear_combination d^2 * hh
  apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
  linear_combination -he + first - second

variable {d : ℝ}

theorem sq_le (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) : (2*d)^2 ≤ 1 := by
  nlinarith [hd.1,hd.2]

private theorem A_nonneg (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (n : ℕ) :
    0 ≤ A d n :=
  sum_nonneg fun _ _ => mul_nonneg (g_pos (sq_le hd) _).le (g_pos (sq_le hd) _).le

private theorem A_zero (d : ℝ) : A d 0 = 1 := by simp [A, g_zero]
private theorem A_one (d : ℝ) : A d 1 = 1 := by
  norm_num [A, sum_range_succ, g_zero, g_one]

private theorem A_exp (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (n : ℕ) :
    A d (n+1) ≤ Real.exp (-(n*d^2)) := by
  have dec (k : ℕ) : A d (k+1) ≤ A d k := by
    cases k with
    | zero => rw [A_zero,A_one]
    | succ k =>
      rw [A_rec]; exact sub_le_self _ (mul_nonneg (sq_nonneg d) (A_nonneg hd _))
  induction n with
  | zero => simp [A_one]
  | succ n ih =>
    rw [A_rec]
    have hh := mul_le_mul_of_nonneg_left (dec n) (sq_nonneg d)
    calc
      _ ≤ Real.exp (-(d^2)) * A d (n+1) := by
        linarith only [hh, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(d^2)))
          (A_nonneg hd (n+1))]
      _ ≤ Real.exp (-(d^2)) * Real.exp (-(n*d^2)) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

private theorem A_total (d : ℝ) (n : ℕ) :
    d^2 * (∑ i ∈ range n, A d i) = 1-A d (n+1) := by
  induction n with
  | zero => simp [A_one]
  | succ n ih => rw [sum_range_succ, mul_add, ih, A_rec]; ring

private theorem A_triangle (d : ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range N, A d i) =
      ∑ i ∈ range N, g (2*d) i * ∑ j ∈ range (N-i), g (2*d) j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [show (∑ i ∈ range (n+1), A d i) = _ from
    Renewal.triangular (fun i j => g (2*d) i * g (2*d) j) n]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [mul_sum, show n.succ-i=n-i+1 by omega]

/-- The expected cost at a finite cap is close to the ideal work 1/d. -/
theorem cost_bounds (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) {N : ℕ} (hN : 0 < N) :
    0 ≤ 1-d*cost (2*d) N ∧ 1-d*cost (2*d) N ≤ Real.exp (-(N*d^2)) := by
  have pos (i : ℕ) := (g_pos (sq_le hd) i).le
  have mono {k j : ℕ} (h : k ≤ j) : cost (2*d) k ≤ cost (2*d) j :=
    sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => pos _
  have low : (∑ i ∈ range N, A d i) ≤ cost (2*d) N ^ 2 := by
    rw [A_triangle d hN, sq]
    conv => rhs; lhs; unfold cost
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mono (Nat.sub_le N i)) (pos i)
  have high : cost (2*d) N ^ 2 ≤ ∑ i ∈ range (2*N), A d i := by
    rw [A_triangle d (by omega : 0 < 2*N), sq]
    conv => lhs; lhs; unfold cost
    rw [sum_mul]
    refine le_trans (b := ∑ i ∈ range N, g (2*d) i * cost (2*d) (2*N-i)) ?_ ?_
    · refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mono ?_) (pos i)
      have := mem_range.mp hi
      omega
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
        mul_nonneg (pos i) (sum_nonneg fun j _ => pos j)
  have h₁ := mul_le_mul_of_nonneg_left high (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_left low (sq_nonneg d)
  rw [A_total, ← mul_pow] at h₁ h₂
  have hu : d*cost (2*d) N ≤ 1 := by nlinarith only [h₁,A_nonneg hd (2*N+1)]
  have hp : 0 ≤ d*cost (2*d) N := mul_nonneg hd.1.le (sum_nonneg fun i _ => pos i)
  exact ⟨sub_nonneg.mpr hu, by linarith only [h₂, mul_le_of_le_one_left hp hu, A_exp hd N]⟩

end
end ThresholdHC.Universal.Tail
