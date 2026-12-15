import ThresholdHC.Tilt.FlowTotals
import ThresholdHC.Tilt.Ratio
import ThresholdHC.Universal.BinomialSquare

/-!
# From binomial survival probabilities to the normalized recurrence

The coefficient alpha is obtained by dividing the original three-term
recurrence by fair survival at the new depth. Only this fair reference
requires a strictly positive survival weight.
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset Universal.BinomialSquare

def fair (n : ℕ) := original (1/2) n
def normalized (p : ℝ) (n : ℕ) := original p n / fair n

private theorem as_sum (p : ℝ) (n : ℕ) : original p n = S (p/2) ((1-p)/2) n := by
  unfold original S
  refine sum_congr rfl fun k hk => ?_
  have h : (2:ℝ)^n = 2^k * 2^(n-k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold mass w
  rw [div_pow, div_pow, h]
  ring

theorem original_zero (p : ℝ) : original p 0 = 1 := by simp [original,mass]

theorem original_one (p : ℝ) : original p 1 = 1/2 := by
  simp [original,mass,sum_range_succ]
  ring

theorem fair_rec (j : ℕ) :
    (2*(j:ℝ)+2)*fair (j+1) = (2*(j:ℝ)+1)*fair j := by
  simp only [fair,as_sum]
  linear_combination 2 * Universal.BinomialSquare.next (1/2/2) ((1-1/2)/2) j

theorem fair_pos (n : ℕ) : 0 < fair n := by
  induction n with
  | zero => simp [fair,original_zero]
  | succ n ih =>
    have hp : 0 < (2*(n:ℝ)+2)*fair (n+1) := by rw [fair_rec]; positivity
    exact pos_of_mul_pos_right hp (by positivity)

theorem fair_mul_normalized (p : ℝ) (j : ℕ) : fair j * normalized p j = original p j :=
  mul_div_cancel₀ _ (fair_pos j).ne'

theorem norm_zero (p : ℝ) : normalized p 0 = 1 := by simp [normalized,fair,original_zero]

theorem norm_one (p : ℝ) : normalized p 1 = 1 := by norm_num [normalized,fair,original_one]

theorem norm_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (j : ℕ) : 0 ≤ normalized p j := by
  refine div_nonneg (sum_nonneg fun k _ => ?_) (fair_pos j).le
  have := hp.1
  have := sub_nonneg.mpr hp.2
  unfold mass
  positivity

theorem original_step (p : ℝ) (n : ℕ) :
    ((n:ℝ)+2)*original p (n+2) = ((n:ℝ)+3/2)*original p (n+1) -
      ((n:ℝ)+1)*(p-1/2)^2*original p n := by
  simp only [as_sum]
  linear_combination two_step (p/2) ((1-p)/2) n

private theorem fair_next (n : ℕ) :
    ((n:ℝ)+2)*fair (n+2) = ((n:ℝ)+3/2)*fair (n+1) := by
  have h := fair_rec (n+1)
  push_cast at h
  linear_combination h/2

private theorem fair_alpha (n : ℕ) :
    ((n:ℝ)+2)*fair (n+2)*alpha (n+2:ℕ) = ((n:ℝ)+1)*fair n := by
  have ha : alpha (n+2:ℕ) = 4*((n:ℝ)+1)^2/((2*(n:ℝ)+3)*(2*(n:ℝ)+1)) := by
    unfold alpha
    push_cast
    ring
  rw [fair_next,ha]
  field_simp
  linear_combination 2 * fair_rec n

private theorem normalized_step (p : ℝ) (n : ℕ) :
    normalized p (n+2) = normalized p (n+1) - alpha (n+2:ℕ)*(p-1/2)^2*normalized p n := by
  apply mul_left_cancel₀ (mul_pos (show (0:ℝ) < n+2 by positivity) (fair_pos (n+2))).ne'
  calc
    _ = ((n:ℝ)+2)*original p (n+2) := by rw [mul_assoc, fair_mul_normalized]
    _ = ((n:ℝ)+3/2)*original p (n+1) - ((n:ℝ)+1)*(p-1/2)^2*original p n :=
      original_step p n
    _ = ((n:ℝ)+2)*fair (n+2)*normalized p (n+1) -
          ((n:ℝ)+2)*fair (n+2)*alpha (n+2:ℕ)*(p-1/2)^2*normalized p n := by
      rw [fair_alpha, fair_next, ← fair_mul_normalized p (n+1), ← fair_mul_normalized p n]
      ring
    _ = _ := by ring

theorem norm_step (p : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    normalized p j = normalized p (j-1) - alpha j * (p-1/2)^2 * normalized p (j-2) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 2 n, show n+2-1=n+1 by omega, Nat.add_sub_cancel]
  exact normalized_step p n

end ThresholdHC.Tilt
