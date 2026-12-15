import ThresholdHC.SharpConstants.FiniteFlowSound
import ThresholdHC.SharpConstants.HeatBarriers

/-!
# Using the verified scores after the first 400 transitions

A live entry of row 1023 has an odd position and lies below the encoded
edge. The square root for this particular row equals 32 exactly, so the
two integer tests compare the score bracket with both polynomials
without rounding. The intermediate rows need only their exit score.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.FlowCheck
variable {w : ℕ → ℕ}

theorem Sound.base (h : Sound w) : HeatStrip.base := by
  intro s hs hp hm
  have hi := h.inside (by decide) hs hp hm
  have hz := h.score (by decide) hs hp hm
  unfold z at hz
  have hrow := h 1023 (by decide)
  rw [test, ite_eq_left (show (1023:ℕ) = 1023 from rfl)] at hrow
  simp only [Bool.and_eq_true] at hrow
  have hc := checkAll_spec hrow.2 (s/2) (Nat.div_le_div_right hi)
  simp only [baseTest, show 2*(s/2)+1=s by omega, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h₁ := (Nat.cast_le (α := ℝ)).mpr hc.1
  have h₂ := (Nat.cast_le (α := ℝ)).mpr hc.2
  push_cast at h₁ h₂ hz
  have he : Real.sqrt ((↑(1023:ℕ):ℝ)+1) = 32 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    norm_num
  constructor
  · apply le_of_mul_le_mul_left _ scale_pos
    refine le_trans ?_ hz.1
    rw [HeatStrip.lift, he, HeatStrip.lower]
    linarith only [h₁]
  · apply le_of_mul_le_mul_left _ scale_pos
    refine le_trans hz.2 ?_
    rw [HeatStrip.lift, he, HeatStrip.upper]
    linarith only [h₂]

theorem Sound.late (h : Sound w) (n : ℕ) (hn : 400 ≤ n) (hn' : n < 1023) :
    heatSharpExit n := by
  intro i hi hp hx
  cases i with
  | zero => rw [heatArrival_zero] at hx; exact (lt_irrefl _ hx).elim
  | succ s =>
    have hs : s ≤ n := by omega
    have hpar : s%2 = n%2 := by omega
    have hpos : 0 < heatMass n s :=
      (heatExit_parents n s hs hx).1.trans_le (le_max_right _ _)
    have h₀ : n < 1024 := by omega
    have hloc : s = w n % 100 := h.exit h₀ hs hpar hx
    have hz := h.score h₀ hs hpar hpos
    unfold z at hz
    have hrow := h n h₀
    rw [test, ite_eq_right (not_lt.mpr hn)] at hrow
    simp only [Bool.and_eq_true] at hrow
    have hc := hrow.1.2
    simp only [lateTest, ←hloc, Bool.and_eq_true, decide_eq_true_eq] at hc
    have h₁ := (Nat.cast_le (α := ℝ)).mpr hc.1
    have h₂ := (Nat.cast_le (α := ℝ)).mpr hc.2
    push_cast at h₁ h₂
    rw [heatScore_exit n s hs hx, Nat.cast_succ]
    constructor
    · have hsq := pow_le_pow_left₀ (mul_nonneg scale_pos.le (heatScore_bounds n s).1) hz.2 2
      apply le_of_mul_le_mul_left _ (pow_pos scale_pos 2)
      linarith only [h₁, hsq]
    · apply le_of_mul_le_mul_left _ scale_pos
      linarith only [h₂, hz.1]

end ThresholdHC.SharpConstants.FlowCheck
end
