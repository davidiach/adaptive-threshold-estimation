import ThresholdHC.Universal.GridScale

/-!
# Soundness of the common scale

Every integer division is checked by multiplying its quotient back.
The denominators are positive, and the resulting fractions represent
the seven rational coefficients used in the real chart.
-/
namespace ThresholdHC.Universal.Series.Grid

private def exactTable (hi low : Bool) : Bool :=
  (List.range 36).all fun j => (List.range 7).all fun i =>
    decide (0 < denominator j i ∧
      scale hi low j i * denominator j i = numerator hi low j i)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
private theorem exact_table (hi low : Bool) : exactTable hi low = true := by
  cases hi <;> cases low <;> decide +kernel

private theorem scale_mul (hi low : Bool) {j i : ℕ} (hj : j ≤ 35) (hi' : i ≤ 6) :
    0 < (denominator j i:ℝ) ∧
    (scale hi low j i:ℝ) * (denominator j i:ℝ) = (numerator hi low j i:ℝ) := by
  have ht := exact_table hi low
  simp only [exactTable, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
  exact_mod_cast ht j (by omega) i (by omega)

set_option maxHeartbeats 1500000 in
private theorem coefficient_mul (hi low : Bool) (j i : ℕ) :
    (C:ℝ) * coeff (kval hi) (Hval low) j i * (denominator j i:ℝ) =
      (numerator hi low j i:ℝ) := by
  have hk : correction (kval hi) = ((if hi then 47 else 31 : ℤ):ℝ)/600 := by
    cases hi <;> norm_num [correction,kval]
  have hw : Hval low = ((if low then 28209 else 28210 : ℤ):ℝ)/50000 := by
    cases low <;> norm_num [Hval]
  have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  rcases i with _|_|_|_|_|_|i <;>
    simp only [numerator, denominator, coeff, hk, hw] <;>
    generalize (if low then 28209 else 28210 : ℤ) = y <;>
    generalize (if hi then 47 else 31 : ℤ) = x <;> push_cast <;>
    norm_num <;> field_simp <;> ring

theorem scale_eq (hi low : Bool) {j i : ℕ} (hj : j ≤ 35) (hi' : i ≤ 6) :
    (scale hi low j i : ℝ) = (C:ℝ) * coeff (kval hi) (Hval low) j i := by
  obtain ⟨hd,he⟩ := scale_mul hi low hj hi'
  exact mul_right_cancel₀ hd.ne' (he.trans (coefficient_mul hi low j i).symm)

end ThresholdHC.Universal.Series.Grid
