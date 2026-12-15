import ThresholdHC.Revisits.HardBudget

/-! Exact types for both lower bounds and their sampling interpretations. -/
set_option autoImplicit false
open MeasureTheory ThresholdHC.Revisits

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

section General
open ThresholdHC.Revisits.Envelope

example {B : ℝ} (hb : 39 ≤ B) (p : Ω → Plan ⌊B⌋₊)
    (legal : ∀ a, (p a).atMost (⌊B⌋₊/7) (fun _ => 0) ⌊B⌋₊)
    (ip : Integrable (fun a => (p a).mse (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1) μ)
    (im : Integrable (fun a => (p a).mse (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0) μ) :
    0.50060 * modulus B ⌊B⌋₊ <
      max (Real.sqrt (∫ a, (p a).mse (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1 ∂μ))
        (Real.sqrt (∫ a, (p a).mse (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0 ∂μ)) :=
  one_seventh μ hb p legal ip im

example {m : ℕ} (hm : 39 ≤ m) :
    0 < weak m ∧ weak m < strong m ∧ strong m < 1 ∧
    (m:ℝ) * (strong m)^2 = (2.9:ℝ)^2 :=
  parameters hm

example {m : ℕ} (p : Plan m) (r η θ : ℝ) :
    p.mse r η θ =
      ∑ b : Fin m → Bool, prior b * p.conditional (drift b r η) (fun z => (z-θ)^2) :=
  p.mse_mixture r η θ

example {m : ℕ} (p : Plan m) (d : Fin m → ℝ) (f : ℝ → ℝ) :
    p.pad.conditional d f = p.conditional d f :=
  p.pad_conditional d f
end General

section FourAtoms
open ThresholdHC.Revisits.Affinity

example {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) (p : Ω → Envelope.Plan 256)
    (legal : ∀ a, (p a).atMost 100 (fun _ => 0) 256)
    (ip : Integrable (fun a => mse (p a) true) μ)
    (im : Integrable (fun a => mse (p a) false) μ) :
    0.50055042 * modulus B <
      max (Real.sqrt (∫ a, mse (p a) true ∂μ)) (Real.sqrt (∫ a, mse (p a) false ∂μ)) :=
  hundred_cap μ hb p legal ip im

example (p : Envelope.Plan 256) (plus : Bool) :
    mse p plus = ∑ h, prior4 h * p.conditional (fun j => atomX plus (h j))
      (fun z => (z - target plus)^2) :=
  mse_mixture p plus

example (plus : Bool) : target plus = if plus then 39985/40000 else 15/40000 :=
  target_eq plus

example (j : Fin 4) : |atomX true j| / 2 = |atomX false j| / 2 := same_gaps j

example (B : ℝ) (plus : Bool) :
    modulus B = ∑ j, atomP j * min 1 (1 / ((|atomX plus j| / 2) * Real.sqrt B)) :=
  modulus_eq B plus
end FourAtoms
