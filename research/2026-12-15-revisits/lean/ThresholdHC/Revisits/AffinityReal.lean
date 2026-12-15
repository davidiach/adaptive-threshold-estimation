import ThresholdHC.Revisits.AffinityCheck
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From integer certificates to real likelihoods

The likelihood of a single coin depends only on its number of flips
and its number of heads. Reversing all four drifts interchanges heads
and tails, so the two experiments use counts k and j−k respectively.
-/

noncomputable section
namespace ThresholdHC.Revisits.Affinity

/-- Likelihood relative to a fair coin of any particular sequence
with k heads among j flips, for a known signed drift x. -/
def likelihood (x : ℝ) (j k : ℕ) : ℝ := (1+x)^k * (1-x)^(j-k)

/-- Marginal likelihood in the positive experiment. -/
def factor (j k : ℕ) : ℝ :=
  (39582 * likelihood 0.000000001 j k + 400 * likelihood 0.178 j k +
    15 * likelihood (-0.368) j k + 3 * likelihood 0.460 j k) / 40000

/-- Certified lower bound on the discounted single-coin affinity. -/
def lower (j k : ℕ) : ℝ := (entry j k : ℝ) / 100000000000000

theorem factor_zero : factor 0 0 = 1 := by norm_num [factor, likelihood]

theorem factor_nonneg (j k : ℕ) : 0 ≤ factor j k := by
  norm_num [factor, likelihood]
  positivity

private theorem likelihood_step (x : ℝ) (j k : ℕ) (hk : k ≤ j) :
    likelihood x (j+1) k + likelihood x (j+1) (k+1) = 2 * likelihood x j k := by
  unfold likelihood
  rw [show j+1-k = j-k+1 by omega, show j+1-(k+1) = j-k by omega,
    pow_succ, pow_succ]
  ring

theorem factor_step (j k : ℕ) (hk : k ≤ j) :
    (factor (j+1) k + factor (j+1) (k+1))/2 = factor j k := by
  unfold factor
  linarith only [likelihood_step 0.000000001 j k hk, likelihood_step 0.178 j k hk,
    likelihood_step (-0.368) j k hk, likelihood_step 0.460 j k hk]

private theorem likelihood_eq (j k : ℕ) (hk : k ≤ j) (x a b : ℝ)
    (ha : 1+x = a/1000000000) (hb : 1-x = b/1000000000) :
    likelihood x j k = a^k * b^(j-k) / 1000000000^j := by
  rw [likelihood, ha, hb, div_pow, div_pow, div_mul_div_comm, ← pow_add,
    Nat.add_sub_of_le hk]

theorem factor_eq (j k : ℕ) (hk : k ≤ j) : factor j k = (num j k : ℝ) / den j := by
  rw [factor, likelihood_eq j k hk 0.000000001 1000000001 999999999 (by norm_num) (by norm_num),
    likelihood_eq j k hk 0.178 1178000000 822000000 (by norm_num) (by norm_num),
    likelihood_eq j k hk (-0.368) 632000000 1368000000 (by norm_num) (by norm_num),
    likelihood_eq j k hk 0.460 1460000000 540000000 (by norm_num) (by norm_num)]
  unfold num den
  push_cast
  ring

theorem lower_nonneg (j k : ℕ) : 0 ≤ lower j k := by unfold lower; positivity

theorem lower_zero : lower 0 0 = 1 := by
  norm_num [lower, root]

theorem lower_step (j k : ℕ) (hj : j < 100) (hk : k ≤ j) :
    0.999994396 * lower j k ≤ (lower (j+1) k + lower (j+1) (k+1))/2 := by
  have h : 2*999994396*(entry j k : ℝ) ≤
      1000000000*((entry (j+1) k : ℝ) + entry (j+1) (k+1)) := by exact_mod_cast step j k hj hk
  unfold lower
  linarith only [h]

theorem lower_le (j k : ℕ) (hj : j ≤ 100) (hk : k ≤ j) :
    lower j k ^ 2 ≤ factor j k * factor j (j-k) := by
  have hd : 0 < (den j : ℝ) := by unfold den; positivity
  rw [factor_eq j k hk, factor_eq j (j-k) (Nat.sub_le _ _), lower, div_pow,
    div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity), ← sq, ← mul_pow,
    mul_comm _ (100000000000000^2), ← mul_assoc]
  exact_mod_cast top j k hj hk

end ThresholdHC.Revisits.Affinity
