import ThresholdHC.Revisits.AffinityRisk
import ThresholdHC.Revisits.AffinityBayes
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A 100-flip per-label obstruction at 256 flips

The four-atom likelihoods have an affinity witness which loses at most
one discount factor per observed flip. The chosen label is arbitrary at
each node. The same gap law works for every realization of a private seed.
-/

noncomputable section
namespace ThresholdHC.Revisits.Affinity
open Envelope MeasureTheory

private theorem next_counts (a b : Counts) (i : Fin 256) :
    bump (fun j => a j + b j) i = (fun j => bump a i j + b j) ∧
    bump (fun j => a j + b j) i = (fun j => a j + bump b i j) := by
  constructor <;> funext j <;> by_cases h : j = i <;> simp [bump, h] <;> omega

private theorem next_cap {a b : Counts} (h : ∀ j, a j + b j ≤ 100)
    (i : Fin 256) (hi : a i + b i < 100) :
    ∀ j, bump (fun j => a j + b j) i j ≤ 100 := by
  intro j
  by_cases e : j = i
  · simpa [bump, e] using (show a i + b i + 1 ≤ 100 from hi)
  · simpa [bump, e] using h j

theorem bound_tree (p : Plan 256) {a b : Counts} {t : ℕ}
    (cap : ∀ j, a j + b j ≤ 100) (legal : p.legal 100 (fun j => a j + b j) t) :
    cert t (prob a b) (prob b a) (potential a b) ≤
      (expect true (fun z => (z-39985/40000)^2) p a b +
       expect false (fun z => (z-15/40000)^2) p a b)/2 := by
  induction p generalizing a b t with
  | report z =>
    change t = 0 at legal
    subst t
    simpa only [expect, ite_true, Bool.false_eq_true, ite_false] using
      leaf z (prob_nonneg a b) (prob_nonneg b a) (potential_nonneg a b) (potential_le a b cap)
  | flip i p q ih₁ ih₂ =>
    rw [Plan.legal] at legal
    obtain ⟨ht,hi,hp,hq⟩ := legal
    cases t with
    | zero => omega
    | succ t =>
      have h := next_cap cap i hi
      obtain ⟨hl,hr⟩ := next_counts a b i
      rw [hl] at hp
      rw [hr] at hq
      have h₁ := ih₁ (a := bump a i) (b := b) (by rw [hl] at h; exact h) hp
      have h₂ := ih₂ (a := a) (b := bump b i) (by rw [hr] at h; exact h) hq
      apply (cert_step t (prob_step a b i) (prob_step b a i) (potential_step a b i hi)).trans
      simp only [expect]
      rw [Nat.add_sub_cancel] at h₁ h₂
      linarith only [h₁,h₂]

theorem deterministic (p : Plan 256) (hp : p.legal 100 (fun _ => 0) 256) :
    cert 256 1 1 1 ≤ (mse p true + mse p false)/2 := by
  have hh := bound_tree p (a := fun _ => 0) (b := fun _ => 0) (t := 256) (by simp) hp
  simpa only [mse, prob_zero, potential_zero, ite_true, Bool.false_eq_true, ite_false] using hh

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def risk (p : Ω → Plan 256) (plus : Bool) := ∫ a, mse (p a) plus ∂μ

/-- On the real budget window [256,257), the two experiments force
a coefficient exceeding the five-flip value even with the gap law given. -/
theorem hundred {B : ℝ} (hb : B ∈ Set.Ico (256:ℝ) 257) (p : Ω → Plan 256)
    (legal : ∀ a, (p a).legal 100 (fun _ => 0) 256)
    (ip : Integrable (fun a => mse (p a) true) μ)
    (im : Integrable (fun a => mse (p a) false) μ) :
    0.50055042 * modulus B <
      max (Real.sqrt (risk μ p true)) (Real.sqrt (risk μ p false)) := by
  let c := cert 256 1 1 1
  have hi : ∫ _ : Ω, 2*c ∂μ ≤ ∫ a, (mse (p a) true + mse (p a) false) ∂μ := by
    apply integral_mono (integrable_const _) (ip.add im)
    intro a
    exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp (deterministic (p a) (legal a))
  rw [integral_const, probReal_univ, one_smul, integral_add ip im] at hi
  have hh : c ≤ max (risk μ p true) (risk μ p false) := by
    have e : 2*c ≤ risk μ p true + risk μ p false := hi
    linarith only [e, le_max_left (risk μ p true) (risk μ p false),
      le_max_right (risk μ p true) (risk μ p false)]
  have g := Real.lt_sqrt_of_sq_lt ((root_bound hb.1).trans_le hh)
  rcases max_choice (risk μ p true) (risk μ p false) with h | h <;> rw [h] at g
  · exact g.trans_le (le_max_left _ _)
  · exact g.trans_le (le_max_right _ _)

end ThresholdHC.Revisits.Affinity
end
