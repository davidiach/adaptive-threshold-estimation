import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shift identities for squared binomial weights

Moving the k² and (n-k)² factors down one row gives both a first
moment identity and a three-term recurrence for the total weight.
-/

noncomputable section
namespace ThresholdHC.Universal
open Finset
namespace BinomialSquare

def w (X Y : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ)^2 * X^k * Y^(n-k)

def S (X Y : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), w X Y n k

theorem w_up (X Y : ℝ) (n k : ℕ) :
    w X Y (n+1) (k+1) * ((k:ℝ)+1)^2 =
      ((n:ℝ)+1)^2 * X * w X Y n k := by
  have he : (n+1:ℝ) * n.choose k = ((n+1).choose (k+1):ℝ) * (k+1:ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  unfold w
  rw [pow_succ X, Nat.add_sub_add_right]
  calc
    _ = (((n+1).choose (k+1):ℝ) * (k+1:ℝ))^2 *
        X^k * X * Y^(n-k) := by ring
    _ = _ := by rw [← he]; ring

theorem w_down (X Y : ℝ) (n k : ℕ) (hk : k ≤ n) :
    w X Y (n+1) k * ((n:ℝ)+1-k)^2 =
      ((n:ℝ)+1)^2 * Y * w X Y n k := by
  have he : (n.choose k : ℝ) * (n+1:ℝ) =
      ((n+1).choose k : ℝ) * (n+1-(k:ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_sub (show k ≤ n + 1 by omega), Nat.cast_add,
      Nat.cast_one] using h
  unfold w
  rw [show n+1-k=n-k+1 by omega, pow_succ Y]
  calc
    _ = (((n+1).choose k:ℝ) * (n+1-(k:ℝ)))^2 *
        X^k * (Y^(n-k) * Y) := by ring
    _ = _ := by rw [← he]; ring

theorem up (X Y : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ range (n+2), w X Y (n+1) k * (k:ℝ)^2 * f k =
      ((n:ℝ)+1)^2 * X * ∑ k ∈ range (n+1), w X Y n k * f (k+1:ℝ) := by
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro k _
  rw [w_up, mul_assoc]

theorem down (X Y : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ range (n+2), w X Y (n+1) k * ((n:ℝ)+1-k)^2 * f k =
      ((n:ℝ)+1)^2 * Y * ∑ k ∈ range (n+1), w X Y n k * f k := by
  rw [sum_range_succ, mul_sum]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro k hk
  rw [w_down _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hk)), mul_assoc]

def balance (X Y : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), w X Y n k * (2*k-n:ℝ)

theorem balance_eq (X Y : ℝ) (n : ℕ) :
    balance X Y (n+1) = ((n:ℝ)+1) * (X-Y) * S X Y n := by
  apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
  have hu := up X Y n (fun _ => 1)
  have hd := down X Y n (fun _ => 1)
  simp only [mul_one] at hu hd
  calc
    _ = (∑ k ∈ range (n+2), w X Y (n+1) k * (k:ℝ)^2) -
        (∑ k ∈ range (n+2), w X Y (n+1) k * ((n:ℝ)+1-k)^2) := by
      unfold balance
      rw [mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      push_cast
      ring
    _ = _ := by rw [hu, hd]; unfold S; ring

theorem next (X Y : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * S X Y (n+1) =
      (2*n+1:ℝ) * (X+Y) * S X Y n - (X-Y) * balance X Y n := by
  have up_sum :
      (∑ k ∈ range (n+1), w X Y n k * ((n+1:ℝ)+2*((n+1:ℝ)-(k+1)))) =
        (2*n+1:ℝ) * S X Y n - balance X Y n := by
    unfold S balance
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have down_sum :
      (∑ k ∈ range (n+1), w X Y n k * ((n+1:ℝ)+2*k)) =
        (2*n+1:ℝ) * S X Y n + balance X Y n := by
    unfold S balance
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  apply mul_left_cancel₀ (show ((n:ℝ)+1)^2 ≠ 0 by positivity)
  calc
    _ = (∑ k ∈ range (n+2), w X Y (n+1) k * (k:ℝ)^2 * ((n+1:ℝ)+2*(n+1-k:ℝ))) +
        (∑ k ∈ range (n+2), w X Y (n+1) k * ((n:ℝ)+1-k)^2 * ((n+1:ℝ)+2*k)) := by
      unfold S
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [up X Y n (fun k => (n+1:ℝ)+2*(n+1-k:ℝ)), down X Y n (fun k => (n+1:ℝ)+2*k),
        up_sum, down_sum]
      ring

theorem two_step (X Y : ℝ) (n : ℕ) :
    ((n:ℝ)+2) * S X Y (n+2) =
      (2*n+3:ℝ) * (X+Y) * S X Y (n+1) - (X-Y)^2*(n+1:ℝ) * S X Y n := by
  have h := next X Y (n+1)
  rw [balance_eq] at h
  push_cast at h
  linear_combination h

end BinomialSquare
end ThresholdHC.Universal
end
