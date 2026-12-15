import ThresholdHC.Deep.Tensor
import ThresholdHC.Deep.Pilot
import ThresholdHC.Deep.Uniform
import ThresholdHC.Deep.Hundred

/-! Exact types for the sign reduction and the two visit frequencies. -/
set_option autoImplicit false
open MeasureTheory ThresholdHC.Deep
open ThresholdHC.Revisits.Envelope (Plan)

section Pilot

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s w : Ω → ℝ) (h V first second : Ω × Ω → ℝ) (C ε : ℝ)
    (is : Integrable s μ) (iw : Integrable w μ)
    (i₁ : Integrable first (μ.prod μ)) (i₂ : Integrable second (μ.prod μ))
    (hs : ∀ i, |s i| ≤ 1)
    (hh : ∀ x, h x ≤ 1/2-ε/4)
    (hf : ∀ x, first x = (h x * s x.1 + h x.swap * s x.2)/2)
    (hv : ∀ x, second x ≤ V x + ε*(1-s x.1*s x.2)/2)
    (hb : ∀ x, 1-h x-h x.swap+V x ≤ (2*C)^2*w x.1*w x.2) :
    (∫ x, second x ∂μ.prod μ) - 2*(∫ i, s i ∂μ)*(∫ x, first x ∂μ.prod μ) +
      (∫ i, s i ∂μ)^2 ≤ (2*C)^2 * (∫ i, w i ∂μ)^2 :=
  pilot_signed_bound μ s w h V first second C ε is iw i₁ i₂ hs hh hf hv hb

end Pilot

section Uniform
open ThresholdHC.Revisits.Envelope

example {Ω : Type*} [MeasurableSpace Ω]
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
      (∫ a, envelopeHit (p a) (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) ∂μ)) / 2 :=
  uniform_frequency μ hb p legal ip im jp jm sp sm

end Uniform

section Hundred
open ThresholdHC.Revisits.Affinity

example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) (p : Ω → Plan 256)
    (legal : ∀ a, (p a).atMost 256 (fun _ => 0) 256)
    (ip : Integrable (fun a => mse (p a) true) μ)
    (im : Integrable (fun a => mse (p a) false) μ)
    (jp : Integrable (fun a => hundredHit (p a) true) μ)
    (jm : Integrable (fun a => hundredHit (p a) false) μ)
    (sp : Real.sqrt (risk μ p true) ≤ 0.5005478 * modulus B)
    (sm : Real.sqrt (risk μ p false) ≤ 0.5005478 * modulus B) :
    1/100000 < ((∫ a, hundredHit (p a) true ∂μ) + (∫ a, hundredHit (p a) false ∂μ)) / 2 :=
  hundred_frequency μ hb p legal ip im jp jm sp sm

end Hundred

section Product
variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

example (p r : Ω → ℝ) (q s : Γ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ j, 0 ≤ q j) (hs : ∀ j, 0 ≤ s j)
    (hp1 : ∑ i, p i = 1) (hr1 : ∑ i, r i = 1)
    (hq1 : ∑ j, q j = 1) (hs1 : ∑ j, s j = 1)
    (σ : Ω ≃ Ω) (h₁ : ∀ i, p (σ i) = r i) (h₀ : ∀ i, r (σ i) = p i) :
    1 - residual (tensorWeight p q) (tensorWeight r s) ≤
      (1 - residual p r) + (1 - residual q s) :=
  residual_loss_tensor p r q s hp hr hq hs hp1 hr1 hq1 hs1 σ h₁ h₀

example (p r z : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 ≤ r i) :
    residual p r / 4 ≤ ((∑ i, p i * (z i-1)^2) + (∑ i, r i * (z i)^2))/2 :=
  residual_bayes p r z hp hr

end Product
