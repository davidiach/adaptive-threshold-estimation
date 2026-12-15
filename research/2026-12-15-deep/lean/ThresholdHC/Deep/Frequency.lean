import ThresholdHC.Deep.Cut

/-!
# From a loss bound after truncation to a frequency bound

First average the truncation penalty over the independent hidden label
types. Then integrate the resulting inequality over the private seed.
Only the original losses and the hit probabilities need to be integrable.
-/

noncomputable section
namespace ThresholdHC.Deep
open ThresholdHC.Revisits.Envelope MeasureTheory Finset

section Mixtures
variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- Probability of requesting flip N+1 of some label, averaged over
latent states b with probabilities w b and fixed drift vectors d b. -/
def hitMass (p : Plan m) (N : ℕ) (w : ι → ℝ) (d : ι → Fin m → ℝ) : ℝ :=
  ∑ b, w b * hit p N (fun _ => 0) (d b)

theorem hitMass_mem (p : Plan m) (N : ℕ) (w : ι → ℝ) (d : ι → Fin m → ℝ)
    (hw : ∀ b, 0 ≤ w b) (ht : ∑ b, w b = 1) (hd : ∀ b i, |d b i| ≤ 1) :
    hitMass p N w d ∈ Set.Icc (0:ℝ) 1 := by
  have hh (b : ι) := hit_mem p N (fun _ => 0) (d b) (hd b)
  constructor
  · exact sum_nonneg fun b _ => mul_nonneg (hw b) (hh b).1
  · exact le_trans (sum_le_sum fun b _ =>
      mul_le_of_le_one_right (hw b) (hh b).2) ht.le

theorem mixture_cut_loss (p : Plan m) (N : ℕ) (w : ι → ℝ) (d : ι → Fin m → ℝ)
    (hw : ∀ b, 0 ≤ w b) (hd : ∀ b i, |d b i| ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (∑ b, w b * (cut p N (fun _ => 0)).conditional (d b) (fun z => (z-θ)^2)) ≤
      (∑ b, w b * p.conditional (d b) (fun z => (z-θ)^2)) + hitMass p N w d / 4 := by
  rw [hitMass, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [mul_div_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (cut_loss p N _ (d b) (hd b) hθ) (hw b)

end Mixtures

/-- If the two original RMS errors are at most a, and the average
squared error after truncation is at least c for each seed, then the
average probability of exceeding the limit is at least 4(c-a²).
We state a strict inequality for any smaller threshold f. -/
theorem average_frequency {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R₁ R₂ H₁ H₂ : Ω → ℝ} {a c f : ℝ}
    (i₁ : Integrable R₁ μ) (i₂ : Integrable R₂ μ)
    (j₁ : Integrable H₁ μ) (j₂ : Integrable H₂ μ)
    (h : ∀ t, c ≤ (R₁ t + H₁ t / 4 + (R₂ t + H₂ t / 4)) / 2)
    (s₁ : Real.sqrt (∫ t, R₁ t ∂μ) ≤ a) (s₂ : Real.sqrt (∫ t, R₂ t ∂μ) ≤ a)
    (hc : a^2 + f/4 < c) :
    f < ((∫ t, H₁ t ∂μ) + (∫ t, H₂ t ∂μ)) / 2 := by
  have i₁' : Integrable (fun t => R₁ t + H₁ t / 4) μ := i₁.add (j₁.div_const 4)
  have i₂' : Integrable (fun t => R₂ t + H₂ t / 4) μ := i₂.add (j₂.div_const 4)
  have hi : (∫ _ : Ω, 2*c ∂μ) ≤
      ∫ t, R₁ t + H₁ t / 4 + (R₂ t + H₂ t / 4) ∂μ := by
    refine integral_mono (integrable_const _) (i₁'.add i₂') fun t => ?_
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp (h t)
  rw [integral_const, probReal_univ, one_smul,
    integral_add i₁' i₂',
    integral_add i₁ (j₁.div_const 4), integral_add i₂ (j₂.div_const 4),
    integral_div, integral_div] at hi
  linarith only [hi, hc, (Real.sqrt_le_iff.mp s₁).2, (Real.sqrt_le_iff.mp s₂).2]

end ThresholdHC.Deep
end
