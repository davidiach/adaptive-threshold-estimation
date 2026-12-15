import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Renewal probabilities after tilting the interval law

Before the cap, multiplying the comparison factors of successive
intervals loses at most their total length divided by twice the cap.
At and beyond the cap, the recurrence preserves the resulting uniform
lower bound. No comparison at the forced last draw is necessary.
-/

namespace ThresholdHC.Tilt
open Finset

/-- Renewal probabilities u for positive integer interval weights w. -/
structure Renewal (w u : ℕ → ℝ) : Prop where
  weight : ∀ j, 0 < j → 0 ≤ w j
  initial : u 0 = 1
  step : ∀ n, u (n+1) = ∑ j ∈ range (n+1), w (j+1) * u (n-j)

variable {w u w' u' : ℕ → ℝ} {N : ℕ}

theorem Renewal.nonneg (h : Renewal w u) (n : ℕ) : 0 ≤ u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [h.initial]; exact zero_le_one
    | succ n =>
      rw [h.step]
      exact sum_nonneg fun j _ =>
        mul_nonneg (h.weight _ (Nat.succ_pos j)) (ih (n-j) (by omega))

private theorem factor_half {j : ℕ} (hj : j < N) :
    (1:ℝ)/2 ≤ 1 - (j:ℝ)/(2*N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : (j:ℝ) ≤ N := by exact_mod_cast hj.le
  have hh : (j:ℝ)/(2*N) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith

private theorem factor_product (N a b : ℕ) :
    1 - ((a+b:ℕ):ℝ)/(2*N) ≤ (1-(a:ℝ)/(2*N)) * (1-(b:ℝ)/(2*N)) := by
  rw [Nat.cast_add, add_div]
  linarith only [mul_nonneg (show 0 ≤ (a:ℝ)/(2*N) by positivity)
    (show 0 ≤ (b:ℝ)/(2*N) by positivity)]

/-- The factor on the renewal mass depends only on elapsed time. -/
theorem renewal_comparison (h : Renewal w u) (h' : Renewal w' u')
    (hd : ∀ j, 0 < j → j < N → (1-(j:ℝ)/(2*N)) * w j ≤ w' j)
    (n : ℕ) (hn : n < N) :
    (1-(n:ℝ)/(2*N)) * u n ≤ u' n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h.initial, h'.initial]
    | succ n =>
      rw [h.step, h'.step, mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      have ha : j+1 < N := by omega
      have hb : n-j < N := by omega
      have he := factor_product N (j+1) (n-j)
      rw [show j+1+(n-j) = n+1 by omega] at he
      have hu := h.nonneg (n-j)
      have hw := h.weight _ (Nat.succ_pos j)
      have hf : 0 ≤ 1 - ((n-j:ℕ):ℝ)/(2*N) := by linarith only [factor_half hb]
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right he (mul_nonneg hw hu)
        _ = (1-((j+1:ℕ):ℝ)/(2*N)) * w (j+1) *
            ((1-((n-j:ℕ):ℝ)/(2*N)) * u (n-j)) := by ring
        _ ≤ _ := mul_le_mul (hd _ (Nat.succ_pos j) ha) (ih _ (by omega) hb)
          (mul_nonneg hf hu) (h'.weight _ (Nat.succ_pos j))

/-- Once a full interval law fits, each new renewal probability is
a convex combination of earlier ones. -/
theorem Renewal.extend (h : Renewal w u) (hN : 0 < N)
    (hm : ∑ j ∈ range N, w (j+1) = 1)
    {a : ℝ} (hb : ∀ n, n < N → a ≤ u n) (n : ℕ) : a ≤ u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact hb n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [h.step]
      calc
        a = (∑ j ∈ range N, w (j+1)) * a := by rw [hm, one_mul]
        _ ≤ ∑ j ∈ range N, w (j+1) * u (n-j) := by
          rw [sum_mul]
          exact sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih _ (by omega)) (h.weight _ (Nat.succ_pos j))
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          fun j _ _ => mul_nonneg (h.weight _ (Nat.succ_pos j)) (h.nonneg _)

/-- The original lower bound below the cap transfers to the tilted
renewal law at all times, with the tilted mean cost in the denominator. -/
theorem renewal_minorization (h : Renewal w u) (h' : Renewal w' u')
    (hN : 0 < N) (hm : ∑ j ∈ range N, w' (j+1) = 1)
    (hd : ∀ j, 0 < j → j < N → (1-(j:ℝ)/(2*N)) * w j ≤ w' j)
    {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (hb : ∀ n, n < N → 0.63/c ≤ u n) (n : ℕ) :
    0.315/c' ≤ u' n := by
  apply h'.extend hN hm _ n
  intro j hj
  calc
    0.315/c' ≤ 0.315/c := div_le_div_of_nonneg_left (by positivity) hc hcc
    _ = 1/2 * (0.63/c) := by ring
    _ ≤ (1-(j:ℝ)/(2*N)) * u j := mul_le_mul (factor_half hj) (hb j hj)
      (by positivity) (by linarith only [factor_half hj])
    _ ≤ u' j := renewal_comparison h h' hd j hj

end ThresholdHC.Tilt
