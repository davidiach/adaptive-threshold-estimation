import ThresholdHC.Universal.Final
import ThresholdHC.Universal.CapProbability

/-!
# Public statements checked independently of the proofs

The upper bound expands the modulus, including the dependence on the
real budget. The lower bound is for predictable balance caps only.
-/

open MeasureTheory ThresholdHC.Universal
set_option autoImplicit false

section Upper
open ThresholdHC.Universal.Reduction

example {Ω : Type*} [MeasurableSpace Ω] (A : Population Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B : ℝ} (hb : 1 ≤ B) :
    Real.sqrt (mse A μ ⌊B⌋₊) ≤
      0.5055 * ∫ a, min 1 (1 / (A.d a * Real.sqrt B)) ∂μ :=
  age_bound A μ hb

example {m : ℕ} (hm : 51 ≤ m) (d : ℝ) (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) :
    loss m ((m+9)/16) d ≤ 0.5055^2 ∧
    ((m:ℝ)+1)*d^2 * loss m ((m+9)/16) d ≤ 0.5055^2 :=
  all_tests hm d hd

example (N : ℕ) (r : ℝ) : ∑ o, Moments.p N r o = 1 :=
  Moments.p_total N r

example {α : Type} [Fintype α] (P : Renewal.Law α) (z : α → ℝ)
    {N m : ℕ} (hN : ∀ a, P.c a ≤ N) (hr : Renewal.Regular N P.survival)
    (hm : 14*N ≤ m+1) :
    let K := (m+1:ℝ) / N
    let D := 1 + (((1+2/(N:ℝ))/3+0.003)/(K-2))
    let R := 1 / (K-3)
    P.completed z m (m+1) (fun n u => (u.2 / n - P.mean z)^2) ≤
      P.cost / (m+1:ℝ) * (∑ a, P.p a * z a ^ 2 * (D + R * P.c a / N)) :=
  P.retained_variance z hN hr hm

example {α : Type} [Fintype α] (P : Renewal.Law α) (z : α → ℝ)
    (m : ℕ) (θ : ℝ) :
    retainedRisk P z m θ =
      P.draw (m+1) (fun xs =>
        let r := P.retain z m xs
        (min 1 (max 0 (1/2+r.2.2/r.1))-θ)^2) :=
  retained_formula P z m θ

example {α : Type} [Fintype α] (P : Renewal.Law α) (z : α → ℝ)
    (t : ℕ) (xs : List α) :
    let r := P.retain z t xs
    r.1 ≤ r.2.1 ∧ r.2.1 ≤ t ∧ r.1 ≤ xs.length ∧
      (r.1 < xs.length → ∃ a, xs[r.1]? = some a ∧ t < r.2.1 + P.c a) :=
  P.retain_feasible z t xs
end Upper

section Lower
open ThresholdHC.Universal.CapRule

example (p : Rule) (y : Report) (B : ℝ) (hB : 256 ≤ B) :
    let m := ⌊B⌋₊
    let r := 4 / Real.sqrt m
    ∃ η δ : ℝ, 0 < η ∧ η < r ∧ r < 1 ∧ (δ = 0 ∨ δ = 1/10) ∧
      (if 4096 ≤ B then (0.5033:ℝ) else 0.5031) *
        ((1-δ) * min 1 (1 / (η/2 * Real.sqrt B)) + δ * min 1 (1 / (r/2 * Real.sqrt B))) <
      max (Real.sqrt (loss p m y δ r η 1)) (Real.sqrt (loss p m y δ (-r) (-η) 0)) :=
  hard_instance p y B hB

example (p : Rule) (m : ℕ) (hm : 0 < m) (δ r η : ℝ) :
    ∑ i ∈ (p.table m).live, probability p m δ r η i = 1 :=
  probability_total p m hm δ r η

example (p : Rule) (m : ℕ) {δ r η : ℝ} (hd : δ ∈ Set.Icc (0:ℝ) 1)
    (hr : r^2 < 1) (he : η^2 < 1)
    (i) (hi : i ∈ (p.table m).live) : 0 ≤ probability p m δ r η i :=
  probability_nonneg p m hd hr he i hi
end Lower
