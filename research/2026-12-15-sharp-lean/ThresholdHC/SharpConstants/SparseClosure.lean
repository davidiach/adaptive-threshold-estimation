import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.SparseShort
import ThresholdHC.SharpConstants.SparseTrial

/-!
# Unbounded expected-work rules with observed sparse prefixes

Each truncated observation records a leaf, including its flip count. The
transition law is specified by a binary experiment, independently of any
terminal payment. The sample space, final stopping time, and output law
are unrestricted except for the prefix conditions and integrability.

A completed leaf can return its conditional mean. On unresolved leaves
use the midpoint. The resulting signed improvement loses at most B/M at
depth M, and the expected work never increases.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory Finset

/-- The expected payoff functional of a prefix. It is weighted by the
likelihood of the label history already present at its root. -/
inductive ObservedPrefix (e : ℝ) (W : Type) (C : W → ℝ) :
    Tape → (ℝ → ℝ → (W → ℝ) → ℝ) → Prop
  | stop (T : Tape) (w : W) (hc : C w = flips T) :
      ObservedPrefix e W C T (fun a b f => likelihood e a b T * f w)
  | flip (i : ℕ) {T : Tape} {P Q : ℝ → ℝ → (W → ℝ) → ℝ} :
      ObservedPrefix e W C (read T i true) P → ObservedPrefix e W C (read T i false) Q →
      ObservedPrefix e W C T (fun a b f => (P a b f + Q a b f)/2)
  | mix {T : Tape} {P Q : ℝ → ℝ → (W → ℝ) → ℝ} (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
      ObservedPrefix e W C T P → ObservedPrefix e W C T Q →
      ObservedPrefix e W C T (fun a b f => p*P a b f+(1-p)*Q a b f)
  | random {T : Tape} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (P : Ω → ℝ → ℝ → (W → ℝ) → ℝ)
      (h : ∀ ω, ObservedPrefix e W C T (P ω))
      (hi : ∀ a b f, Integrable (fun ω => P ω a b f) μ) :
      ObservedPrefix e W C T (fun a b f => ∫ ω, P ω a b f ∂μ)

theorem ObservedPrefix.realize {e : ℝ} {W : Type} {C : W → ℝ} {T : Tape}
    {P : ℝ → ℝ → (W → ℝ) → ℝ} (h : ObservedPrefix e W C T P) (Z : W → ℝ) :
    Trial e T (fun a b => P a b C - likelihood e a b T * flips T)
      (fun a b => P a b (fun w => (Z w-target e a b)^2)) := by
  induction h with
  | stop T w hc => simpa [hc] using Trial.stop (e := e) T (Z w)
  | @flip i T P Q _ _ ih₁ ih₂ =>
    have h := Trial.flip i ih₁ ih₂
    convert h using 1
    funext a b
    simp only [flips_read,Nat.cast_add,Nat.cast_one]
    rw [← likelihood_split e a b T i]
    ring
  | mix p hp _ _ ih₁ ih₂ =>
    convert Trial.mix p hp ih₁ ih₂ using 1
    funext a b
    ring
  | @random T Ω _ μ _ P _ hi ih =>
    have h := Trial.random μ _ _ ih
      (fun a _ b _ => (hi a b C).sub (integrable_const _)) (fun a _ b _ => hi _ _ _)
    convert h using 1
    funext a b
    rw [integral_sub (hi _ _ _) (integrable_const _),integral_const,probReal_univ,one_smul]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every finite horizon has an observed adaptive prefix. At each leaf
strictly before the horizon the output kernel is parameter-independent.
Here X estimates the positive fraction and may be any real number. -/
def HasSparsePrefixes (e : ℝ) (ν : ℝ → ℝ → Measure Ω)
    (T : Ω → ℕ) (X : Ω → ℝ) : Prop :=
  ∀ M : ℕ, 0 < M →
  ∃ (m : ℕ) (C : Fin m → ℝ) (P : ℝ → ℝ → (Fin m → ℝ) → ℝ)
    (leaf : Ω → Fin m) (Y : Fin m → Measure ℝ),
    ObservedPrefix e (Fin m) C [] P ∧ Measurable leaf ∧ (∀ w, 0 ≤ C w) ∧
    ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      (∀ f, P a b f = ∑ w, (ν a b).real {ω | leaf ω = w} * f w) ∧
      (∀ᵐ ω ∂ν a b, C (leaf ω) = min (T ω:ℝ) (M:ℝ)) ∧
      ∀ w, C w < M →
        ((ν a b).restrict {ω | leaf ω = w}).map X = ν a b {ω | leaf ω = w} • Y w

/-- The work and risk conditions are imposed simultaneously for every
sign law. Explicit integrability rules out spurious zero Bochner integrals. -/
def SparseGuarantee (B e G : ℝ) (ν : ℝ → ℝ → Measure Ω)
    (T : Ω → ℕ) (X : Ω → ℝ) : Prop :=
  ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
    let θ := (1+target e a b)/2
    IsProbabilityMeasure (ν a b) ∧ Integrable (fun ω => (T ω:ℝ)) (ν a b) ∧
    Integrable (fun ω => (X ω-θ)^2) (ν a b) ∧
    (∫ ω, (T ω:ℝ) ∂ν a b) ≤ B ∧ 4*(∫ ω, (X ω-θ)^2 ∂ν a b) ≤ 1-G

variable {e B G : ℝ} {ν : ℝ → ℝ → Measure Ω} {T : Ω → ℕ} {X : Ω → ℝ}

theorem HasSparsePrefixes.truncate (hp : HasSparsePrefixes e ν T X)
    (he : e ∈ Ioo (0:ℝ) (1/2)) (hX : Measurable X)
    (hg : SparseGuarantee B e G ν T X) (M : ℕ) (hM : 0 < M) :
    G-B/M ∈ expectedImprovements B e := by
  obtain ⟨m,C,P,leaf,Y,tree,hl,hc,h⟩ := hp M hM
  let Z := fun w => if C w < M then (∫ y, y ∂Y w) else 1/2
  refine ⟨_,_,tree.realize (fun w => 2*Z w-1),?_⟩
  intro a ha b hb
  obtain ⟨hν,ht,hx,hw,hr⟩ := hg a ha b hb
  obtain ⟨hm,hc',hy⟩ := h a ha b hb
  let θ := (1+target e a b)/2
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (target_abs ⟨he.1.le,he.2.le⟩ ha hb)
    unfold θ
    constructor <;> linarith
  have hh := prefix_truncation (ν := ν a b) leaf hl X hX T C Y M (by exact_mod_cast hM)
    hc' hy θ hθ B ((1-G)/4) ht hx hw (by linarith only [hr]) hc
  constructor
  · simp only [hm,flips,List.map_nil,List.sum_nil,Nat.cast_zero,mul_zero,sub_zero]
    exact hh.1
  · rw [hm,show (∑ w, (ν a b).real {ω | leaf ω = w} * (2*Z w-1-target e a b)^2) =
        4*(∑ w, (ν a b).real {ω | leaf ω = w} * (Z w-θ)^2) from by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          unfold θ
          ring]
    have h₀ : B/(4*M) = (B/M)/4 := by ring
    have hu : (∑ w, (ν a b).real {ω | leaf ω = w} * (Z w-θ)^2) ≤ (1-G)/4 + B/(4*M) := hh.2
    linarith only [hu,h₀]

theorem HasSparsePrefixes.gain_le (hp : HasSparsePrefixes e ν T X)
    (he : e ∈ Ioo (0:ℝ) (1/2)) (hX : Measurable X)
    (hB : 0 ≤ B) (hg : SparseGuarantee B e G ν T X) : G ≤ expectedGain B e := by
  by_contra! h
  obtain ⟨M,hM⟩ := exists_nat_gt (B/(G-expectedGain B e))
  have hg' := sub_pos.mpr h
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  have hl : G-B/M ≤ expectedGain B e := le_csSup (expectedImprovements_bddAbove B he)
    (hp.truncate he hX hg M (by exact_mod_cast hm))
  have hu : B/M < G-expectedGain B e := (div_lt_iff₀ hm).mpr
    (by linarith only [(div_lt_iff₀ hg').mp hM])
  linarith

end ThresholdHC.SharpConstants.Sparse
end
