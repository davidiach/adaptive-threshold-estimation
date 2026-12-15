import ThresholdHC.Deep.Frequency

/-!
# Frequency of a long visit in the two-type experiments

A rule attaining the stated RMS coefficient must exceed one seventh
of the full flip budget on one label with positive probability. The
bound averages the two experiments equally and includes private
randomness and voluntary early reports.
-/

noncomputable section
namespace ThresholdHC.Deep
open ThresholdHC.Revisits.Envelope MeasureTheory

variable {m : ℕ}

/-- The event concerns all visits to one label combined, whether or
not they were consecutive. The drifts r and η have the same sign. -/
def envelopeHit (p : Plan m) (r η : ℝ) : ℝ :=
  hitMass p (m/7) prior (fun b => drift b r η)

private theorem envelope_cut (p : Plan m) {r η θ : ℝ}
    (hr : |r| ≤ 1) (he : |η| ≤ 1) (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (cut p (m/7) (fun _ => 0)).mse r η θ ≤
      p.mse r η θ + envelopeHit p r η / 4 := by
  rw [Plan.mse_mixture, Plan.mse_mixture]
  refine mixture_cut_loss p (m/7) prior (fun b => drift b r η) prior_nonneg ?_ hθ
  intro b i
  unfold drift
  split
  · exact hr
  · exact he

/-- The capped lower bound applies to each fixed seed after truncation
and padding. Only the truncation can change the report. -/
theorem envelope_penalty (hm : 39 ≤ m) (p : Plan m)
    (legal : p.atMost m (fun _ => 0) m) :
    (0.50060 * (124/125 + 2/(2.9*125)))^2 ≤
      (p.mse (strong m) (weak m) 1 + envelopeHit p (strong m) (weak m) / 4 +
       (p.mse (-strong m) (-weak m) 0 + envelopeHit p (-strong m) (-weak m) / 4)) / 2 := by
  obtain ⟨h₀,h₁,h₂,he⟩ := parameters hm
  have hr := h₀.trans h₁
  have hs : |strong m| ≤ 1 := by rw [abs_of_pos hr]; exact h₂.le
  have hw : |weak m| ≤ 1 := by rw [abs_of_pos h₀]; exact (h₁.trans h₂).le
  let q := cut p (m/7) (fun _ => 0)
  have hq : q.pad.legal (m/7) (fun _ => 0) m := by
    exact q.pad_legal (by omega) (cut_atMost p _ _ legal)
  have hl := revisit_bound q.pad hm (by omega) hr he
    (show weak m = 1/(1000000*m) from rfl) hq
  rw [Plan.pad_mse, Plan.pad_mse] at hl
  have hc := cert_root hm hr he (show weak m = 1/(1000000*m) from rfl)
  refine (hc.le.trans hl).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact add_le_add (envelope_cut p hs hw ⟨zero_le_one, le_rfl⟩)
    (envelope_cut p (by rw [abs_neg]; exact hs) (by rw [abs_neg]; exact hw)
      ⟨le_rfl, zero_le_one⟩)

/-- At every real budget B ≥ 39, a rule within the coefficient 0.500548
on both experiments must cross the one-seventh limit with probability
strictly above 1/5000 under their equal mixture. -/
theorem uniform_frequency {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : 39 ≤ B) (p : Ω → Plan ⌊B⌋₊)
    (legal : ∀ a, (p a).atMost ⌊B⌋₊ (fun _ => 0) ⌊B⌋₊)
    (ip : Integrable (fun a => (p a).mse (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1) μ)
    (im : Integrable (fun a => (p a).mse (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0) μ)
    (jp : Integrable (fun a => envelopeHit (p a) (strong ⌊B⌋₊) (weak ⌊B⌋₊)) μ)
    (jm : Integrable (fun a => envelopeHit (p a) (-strong ⌊B⌋₊) (-weak ⌊B⌋₊)) μ)
    (sp : Real.sqrt (risk μ p (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1) ≤ 0.500548 * modulus B ⌊B⌋₊)
    (sm : Real.sqrt (risk μ p (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0) ≤ 0.500548 * modulus B ⌊B⌋₊) :
    1/5000 < ((∫ a, envelopeHit (p a) (strong ⌊B⌋₊) (weak ⌊B⌋₊) ∂μ) +
      (∫ a, envelopeHit (p a) (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) ∂μ)) / 2 := by
  have hm : 39 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; assumption)
  refine average_frequency μ ip im jp jm (fun a => envelope_penalty hm (p a) (legal a))
    sp sm ?_
  have h := mul_le_mul_of_nonneg_left (modulus_le hm (Nat.floor_le (show 0 ≤ B by linarith)))
    (by norm_num : (0:ℝ) ≤ 0.500548)
  have hs := pow_le_pow_left₀ (Real.sqrt_le_iff.mp sp).1 h 2
  exact lt_of_le_of_lt (add_le_add_left hs _) (by norm_num)

end ThresholdHC.Deep
end
