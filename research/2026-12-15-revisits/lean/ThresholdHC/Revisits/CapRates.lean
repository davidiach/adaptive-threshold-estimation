import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform exponential estimates for the one-seventh cap

The upper estimate subdivides the fixed exponent into sixteen parts
to keep the rational bound on the exponential tight. The lower estimate
uses the largest possible squared drift, attained at budget 39.
-/
namespace ThresholdHC.Revisits.Envelope

theorem rates {m : ℕ} {r : ℝ} (hm : 39 ≤ m) (hr : 0 < r)
    (he : (m:ℝ)*r^2 = (2.9:ℝ)^2) :
    (1+8*r^2/125^2)^m ≤ (1.004316:ℝ) ∧ (0.957:ℝ)^250 ≤ (1-r^2)^m := by
  constructor
  · let x : ℝ := 8*2.9^2/125^2/16
    have hx : 0 ≤ x := by unfold x; norm_num
    have hx' : x < 1 := by unfold x; norm_num
    calc
      _ ≤ Real.exp (8*r^2/125^2)^m := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact Real.add_one_le_exp _
      _ = Real.exp x ^ 16 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        unfold x
        push_cast
        linarith only [he]
      _ ≤ (1/(1-x))^16 := pow_le_pow_left₀ (Real.exp_nonneg _)
        (Real.exp_bound_div_one_sub_of_interval hx hx') _
      _ ≤ _ := by unfold x; norm_num
  have hm' : (39:ℝ) ≤ m := by exact_mod_cast hm
  have hb : r^2 ≤ 2.9^2/39 := by
    linarith only [he, mul_le_mul_of_nonneg_right hm' (sq_pos_of_pos hr).le]
  have hp : 0 < 1-r^2 := by linarith
  calc
    _ ≤ Real.exp (-0.043) ^ 250 := by
      exact pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.one_sub_le_exp_neg 0.043]) _
    _ ≤ Real.exp (-(r^2/(1-r^2))) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_neg, mul_neg,
        ← mul_div_assoc, he]
      push_cast
      field_simp
      linarith only [hb]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_nonneg _)
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le)
      exact le_of_eq (by field_simp; ring)

end ThresholdHC.Revisits.Envelope
