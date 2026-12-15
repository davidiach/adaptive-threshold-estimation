import ThresholdHC.Revisits.Padding
import ThresholdHC.Revisits.Revisit
import ThresholdHC.Revisits.Affinity
import ThresholdHC.Revisits.AffinityLaw

/-!
# Per-label lower bounds for hard budgets, including early stops

Padding preserves the conditional distribution of the report at every
fixed drift vector. Apply this equality before integrating the private seed.
-/

noncomputable section
namespace ThresholdHC.Revisits
open MeasureTheory Envelope

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

namespace Envelope

theorem Plan.pad_mse {m : ℕ} (p : Plan m) (r η θ : ℝ) :
    p.pad.mse r η θ = p.mse r η θ := by
  simp only [Plan.mse_mixture, Plan.pad_conditional]

/-- A per-label limit of one seventh forces a loss at every budget from 39. -/
theorem one_seventh {B : ℝ} (hb : 39 ≤ B) (p : Ω → Plan ⌊B⌋₊)
    (legal : ∀ a, (p a).atMost (⌊B⌋₊/7) (fun _ => 0) ⌊B⌋₊)
    (ip : Integrable (fun a => (p a).mse (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1) μ)
    (im : Integrable (fun a => (p a).mse (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0) μ) :
    0.50060 * modulus B ⌊B⌋₊ <
      max (Real.sqrt (risk μ p (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1))
        (Real.sqrt (risk μ p (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0)) := by
  have hm : 39 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; assumption)
  have he := long_visit μ hb (fun a => (p a).pad)
    (fun a => (p a).pad_legal (by omega) (legal a))
    (by simpa only [Plan.pad_mse] using ip) (by simpa only [Plan.pad_mse] using im)
  simpa only [risk, Plan.pad_mse] using he

end Envelope

namespace Affinity

theorem pad_mse (p : Plan 256) (plus : Bool) : mse p.pad plus = mse p plus := by
  simp only [mse_mixture, Plan.pad_conditional]

/-- A total of at most 100 observations per label is insufficient even
when a rule can switch or revisit after every observation. -/
theorem hundred_cap {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) (p : Ω → Plan 256)
    (legal : ∀ a, (p a).atMost 100 (fun _ => 0) 256)
    (ip : Integrable (fun a => mse (p a) true) μ)
    (im : Integrable (fun a => mse (p a) false) μ) :
    0.50055042 * modulus B <
      max (Real.sqrt (risk μ p true)) (Real.sqrt (risk μ p false)) := by
  have he := hundred μ hb (fun a => (p a).pad)
    (fun a => (p a).pad_legal (by decide) (legal a))
    (by simpa only [pad_mse] using ip) (by simpa only [pad_mse] using im)
  simpa only [risk, pad_mse] using he

end Affinity
end ThresholdHC.Revisits
end
