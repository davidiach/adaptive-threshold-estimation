import ThresholdHC.Deep.Frequency

/-!
# Frequency of a 101st observation on one label

In the 256-flip window the four-atom pair gives a lower bound on
the probability of crossing 100 observations, counted over all visits
to each label. The bound includes private randomization and early stops.
-/

noncomputable section
namespace ThresholdHC.Deep
open ThresholdHC.Revisits.Affinity MeasureTheory
open ThresholdHC.Revisits.Envelope (Plan)

/-- Probability that at least one label receives a 101st observation
under the indicated sign experiment. -/
def hundredHit (p : Plan 256) (plus : Bool) : ℝ :=
  hitMass p 100 prior4 (fun b i => atomX plus (b i))

private theorem hundred_cut (p : Plan 256) (plus : Bool) :
    mse (cut p 100 (fun _ => 0)) plus ≤ mse p plus + hundredHit p plus / 4 := by
  rw [mse_mixture, mse_mixture]
  refine mixture_cut_loss p 100 prior4 (fun b i => atomX plus (b i)) prior4_nonneg
    (fun b i => (atomX_bounds plus (b i)).2) ?_
  cases plus <;> norm_num [target_eq]

theorem hundred_penalty (p : Plan 256) (legal : p.atMost 256 (fun _ => 0) 256) :
    cert 256 1 1 1 ≤ (mse p true + hundredHit p true / 4 +
      (mse p false + hundredHit p false / 4)) / 2 := by
  let q := cut p 100 (fun _ => 0)
  have hq := q.pad_legal (by decide : 0 < 100) (cut_atMost p 100 _ legal)
  have hl := deterministic q.pad hq
  rw [pad_mse, pad_mse] at hl
  exact hl.trans (div_le_div_of_nonneg_right
    (add_le_add (hundred_cut p true) (hundred_cut p false)) (by norm_num))

/-- The gap modulus stays above 0.996 throughout the window. -/
private theorem hundred_modulus {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) :
    0.996 ≤ modulus B := by
  have hp : 0 < B := by linarith [hb.1]
  have hs : Real.sqrt B ≤ 17 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hb.2]⟩
  have h (x : ℝ) (hx : 0 < x) :
      min 1 (1 / (x * 17)) ≤ min 1 (1 / (x * Real.sqrt B)) :=
    min_le_min le_rfl (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hs hx.le))
  have h₀ := le_trans (a := (1:ℝ)) (by norm_num) (h (0.000000001/2) (by norm_num))
  have h₁ := le_trans (a := (0.66:ℝ)) (by norm_num) (h (0.178/2) (by norm_num))
  have h₂ := le_trans (a := (0:ℝ)) (by norm_num) (h (0.368/2) (by norm_num))
  have h₃ := le_trans (a := (0:ℝ)) (by norm_num) (h (0.460/2) (by norm_num))
  unfold modulus
  linarith only [h₀,h₁,h₂,h₃]

/-- Every rule attaining coefficient 0.5005478 on both four-atom
experiments exceeds 100 observations of one label with probability
strictly above 1/100000 under their equal mixture. -/
theorem hundred_frequency {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) (p : Ω → Plan 256)
    (legal : ∀ a, (p a).atMost 256 (fun _ => 0) 256)
    (ip : Integrable (fun a => mse (p a) true) μ)
    (im : Integrable (fun a => mse (p a) false) μ)
    (jp : Integrable (fun a => hundredHit (p a) true) μ)
    (jm : Integrable (fun a => hundredHit (p a) false) μ)
    (sp : Real.sqrt (risk μ p true) ≤ 0.5005478 * modulus B)
    (sm : Real.sqrt (risk μ p false) ≤ 0.5005478 * modulus B) :
    1/100000 < ((∫ a, hundredHit (p a) true ∂μ) + (∫ a, hundredHit (p a) false ∂μ)) / 2 := by
  refine average_frequency μ ip im jp jm (fun a => hundred_penalty (p a) (legal a))
    sp sm ?_
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.996) (hundred_modulus hb) 2
  refine lt_trans ?_ (root_bound hb.1)
  linarith only [hs]

end ThresholdHC.Deep
end
