import ThresholdHC.SharpConstants.FiniteFlow

/-! Correctness of the integer masses and the local stopping probability. -/
noncomputable section
namespace ThresholdHC.SharpConstants.FlowCheck

theorem frac_step (m s : ℕ) :
    frac m (s+2) =
    (2*(frac m s).2 + (m-s)*(frac m s).1, (m+s+2)*(frac m s).2) := by
  unfold frac
  rw [show (s+2)%2=s%2 by omega, show (s+2)/2=s/2+1 by omega]
  change (2*(fract m (s%2) (s/2)).2 + (m-(2*(s/2)+s%2))*(fract m (s%2) (s/2)).1,
    (m+(2*(s/2)+s%2)+2)*(fract m (s%2) (s/2)).2) = _
  rw [show 2*(s/2)+s%2=s by omega]

theorem frac_pos (m s : ℕ) : 0 < (frac m s).2 := by
  induction s using Nat.twoStepInduction with
  | zero => exact Nat.zero_lt_one
  | one => exact Nat.succ_pos _
  | more s ih _ => rw [frac_step]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem frac_eq (m s : ℕ) (hs : s ≤ m+2) :
    heatQ m s = ((frac m s).1:ℝ) / (frac m s).2 := by
  induction s using Nat.twoStepInduction with
  | zero => change (0:ℝ) = (↑(0:ℕ):ℝ) / ↑(1:ℕ); norm_num
  | one => change 1 / (m+1:ℝ) = (↑(1:ℕ):ℝ) / ↑(m+1); push_cast; rfl
  | more s ih _ =>
    rw [heatQ, ih (by omega), frac_step]
    have hp : (0:ℝ) < (frac m s).2 := by exact_mod_cast frac_pos m s
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (show s ≤ m by omega)]
    field_simp

theorem den_pos (n s : ℕ) : 0 < den n s := Nat.mul_pos (Nat.succ_pos _) (frac_pos _ _)

theorem trunc (a b : ℕ) : (↑(a-b):ℝ) = max 0 ((a:ℝ)-b) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast h))]

theorem raw_eq (n s : ℕ) (hs : s ≤ n+3) :
    heatRaw n s = (((frac (n+1) s).2:ℝ) - ↑(s*(frac (n+1) s).1)) /
      ↑((n+1)*(frac (n+1) s).2) := by
  have hp : (0:ℝ) < (frac (n+1) s).2 := by exact_mod_cast frac_pos _ _
  rw [heatRaw, frac_eq _ _ (by omega)]
  push_cast
  field_simp

theorem scale_max (a b : ℝ) (hb : 0 < b) : max 0 (a/b) = (max 0 a)/b := by
  rcases le_total a 0 with h|h
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg h hb.le), max_eq_left h, zero_div]
  · rw [max_eq_right (div_nonneg h hb.le), max_eq_right h]

theorem weight_left (n s : ℕ) (hs : s ≤ n) :
    heatMass n s = (left n s:ℝ) / den n s := by
  unfold heatMass left den
  rw [raw_eq _ _ (by omega), frac_step]
  simp only [Nat.cast_mul (α := ℝ) (_ - _ : ℕ), trunc]
  rw [scale_max _ _ (by exact_mod_cast Nat.mul_pos (Nat.succ_pos n) (frac_pos (n+1) s))]
  rw [← Nat.mul_assoc, Nat.mul_right_comm, Nat.cast_mul _ (n+1+s+2)]
  have hp : (0:ℝ) < (↑(n+1+s+2:ℕ):ℝ) := by positivity
  exact (mul_div_mul_right _ _ hp.ne').symm

theorem weight_right (n s : ℕ) (hs : s ≤ n) :
    heatMass n (s+2) = (right n s:ℝ) / den n s := by
  unfold heatMass right den
  rw [raw_eq _ _ (by omega), scale_max _ _ (by exact_mod_cast den_pos n s), trunc]

theorem weight_debt (n s : ℕ) (hs : s ≤ n) :
    max 0 (-heatRaw n (s+2)) = (debt n s:ℝ) / den n s := by
  unfold debt den
  rw [raw_eq _ _ (by omega), ← neg_div, neg_sub,
      scale_max _ _ (by exact_mod_cast den_pos n s), trunc]

theorem center_eq (k : ℕ) : center k = k.centralBinom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * (2*k+1) * center k / (k+1) = _
    rw [ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (Nat.succ_pos _)]

theorem checkAll_spec {f : ℕ → Bool} {j : ℕ} (h : checkAll f j = true) :
    ∀ i ≤ j, f i = true := by
  induction j with
  | zero =>
    intro i hi
    rw [show i = 0 by omega]
    exact h
  | succ j ih =>
    change (f (j+1) && checkAll f j) = true at h
    simp only [Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = j+1
    · rw [he]; exact h.1
    · exact ih h.2 i (by omega)

end ThresholdHC.SharpConstants.FlowCheck
