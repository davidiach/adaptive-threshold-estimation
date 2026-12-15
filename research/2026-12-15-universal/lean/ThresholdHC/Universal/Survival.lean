import ThresholdHC.Universal.BinomialSquare

/-!
# Squared likelihood on surviving balance prefixes

The mass of a surviving prefix with k heads in n flips is proportional to
the square of the binomial coefficient. We prove both bounds on the second
moment directly using a three-term recurrence and two inductive bounds.
No generating functions, limits or cutoff in n are needed.
-/

noncomputable section
namespace ThresholdHC.Universal
open Finset
namespace Survival

private def S (r : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ)^2 * ((1+r)^k * (1-r)^(n-k))^2

private theorem eq_S (r : ℝ) (n : ℕ) :
    S r n = BinomialSquare.S ((1+r)^2) ((1-r)^2) n := by
  unfold S BinomialSquare.S BinomialSquare.w
  apply sum_congr rfl
  intro k _
  rw [mul_pow, pow_right_comm _ k, pow_right_comm _ (n-k), mul_assoc]

private theorem two_step (r : ℝ) (n : ℕ) :
    ((n:ℝ)+2) * S r (n+2) =
      (4*n+6:ℝ) * (1+r^2) * S r (n+1) - 16*r^2*(n+1:ℝ) * S r n := by
  simp only [eq_S]
  linear_combination BinomialSquare.two_step ((1+r)^2) ((1-r)^2) n

private theorem base_step (n : ℕ) :
    ((n:ℝ)+1) * S 0 (n+1) = (4*n+2:ℝ) * S 0 n := by
  simp only [eq_S]
  linear_combination BinomialSquare.next ((1+0)^2) ((1-0)^2) n

private theorem S_zero (r : ℝ) : S r 0 = 1 := by simp [S]

private theorem S_one (r : ℝ) : S r 1 = 2*(1+r^2) := by
  rw [S, sum_range_succ, sum_range_succ]
  simp
  ring

private theorem S_nonneg (r : ℝ) (n : ℕ) : 0 ≤ S r n := by
  unfold S
  exact sum_nonneg (fun _ _ => by positivity)

private theorem S_growth {r : ℝ} (hr : r^2 < 1) (n : ℕ) :
    S r (n+1) ≤ 4 * S r n := by
  induction n with
  | zero =>
    rw [S_one, S_zero]
    linarith
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
    rw [two_step]
    have h₁ := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 4*(n+1:ℝ)*r^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hr.le (S_nonneg r (n+1))
    linarith only [h₁, h₂]

private theorem S_abs {r : ℝ} (hr : r^2 < 1) (n : ℕ) : S r n ≤ 4^n := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [pow_succ']
    exact (S_growth hr n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/- The quantity E has only a nonpositive correction term in its recurrence.
Retaining an explicit slack of 2 r² 4^n in the lower bound absorbs that term. -/
private def E (r : ℝ) (n : ℕ) : ℝ :=
  (n+1:ℝ) * S r (n+1) - (4*n+2:ℝ)*r^2 * S r n

private theorem E_step (r : ℝ) (n : ℕ) :
    (n+1:ℝ) * E r (n+1) = (4*n+6:ℝ) * E r n - 4*r^2*S r n := by
  unfold E
  push_cast
  linear_combination ((n:ℝ)+1) * two_step r n

private theorem E_bounds {r : ℝ} (hr : r^2 < 1) (n : ℕ) :
    (1-r^2)*(4*n+2:ℝ)*S 0 n + 2*r^2*4^n ≤ E r n ∧ E r n ≤ (4*n+2:ℝ)*S 0 n := by
  induction n with
  | zero =>
    simp only [E, S_one, S_zero, pow_zero, Nat.cast_zero, Nat.zero_add]
    constructor <;> linarith
  | succ n ih =>
    push_cast
    have low := mul_le_mul_of_nonneg_left ih.1 (show (0:ℝ) ≤ 4*n+6 by positivity)
    have high := mul_le_mul_of_nonneg_left ih.2 (show (0:ℝ) ≤ 4*n+6 by positivity)
    have h := E_step r n
    constructor
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
      rw [pow_succ]
      have h₁ := mul_le_mul_of_nonneg_left (S_abs hr n) (show (0:ℝ) ≤ 4*r^2 by positivity)
      linear_combination low + h₁ - h + (1-r^2)*(4*n+6:ℝ)*base_step n
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
      have h₁ := mul_nonneg (show (0:ℝ) ≤ 4*r^2 by positivity) (S_nonneg r n)
      linear_combination high + h₁ + h - (4*n+6:ℝ)*base_step n

private theorem bounds {r : ℝ} (hr : r^2 < 1) (n : ℕ) :
    S 0 n ≤ S r n ∧ (1-r^2) * S r n ≤ S 0 n := by
  induction n with
  | zero =>
    simp only [S_zero]
    constructor <;> nlinarith
  | succ n ih =>
    obtain ⟨hl,hu⟩ := E_bounds hr n
    unfold E at hl hu
    have h₁ := mul_le_mul_of_nonneg_left ih.1 (show (0:ℝ) ≤ (4*n+2:ℝ)*r^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ih.2 (show (0:ℝ) ≤ (4*n+2:ℝ)*r^2 by positivity)
    have h₃ : 0 ≤ 2*r^2*4^n := by positivity
    constructor
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
      linear_combination hl + h₁ + h₃ + base_step n
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+1 by positivity)
      have h₄ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hr.le)
      linear_combination h₄ + h₂ - base_step n

end Survival

/-- After dividing by the surviving mass, the conditional second moment
is between one and the reciprocal of 1-r² for every prefix length. -/
theorem survival_bounds (n : ℕ) {r : ℝ} (hr : r^2 < 1) :
    let S := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2 * ((1+r)^k * (1-r)^(n-k))^2
    let T := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)^2
    T ≤ S ∧ (1-r^2)*S ≤ T := by
  simpa only [Survival.S, add_zero, sub_zero, one_pow, mul_one]
    using Survival.bounds hr n

end ThresholdHC.Universal
end
