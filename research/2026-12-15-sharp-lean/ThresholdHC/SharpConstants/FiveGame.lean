import ThresholdHC.SharpConstants.FiveCoins
import ThresholdHC.SharpConstants.FiveFixed
import ThresholdHC.SharpConstants.FiveUniform

/-!
# Strict separation of the two optimization orders at every five-flip budget

A private seed chooses an ordered sampling and payment tree. Any branch
may choose any previous label or a fresh one. An early answer can simply
be repeated on all its extensions to depth five. The squared coefficients
are the infima of achievable uniform bounds. Known-law rules choose the
seed experiment and tree maps after the law is specified.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory Set Filter Topology
open ThresholdHC.Tier6 (Gap modulus)
open Sparse (Policy)

structure Rule where
  Ω : Type
  [space : MeasurableSpace Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  p : Ω → Policy 5 5
  z : Ω → Sparse.Pay 5

attribute [local instance] Rule.space Rule.prob

def Rule.covers (R : Rule) (μ : Measure Gap) (B C : ℝ) :=
  ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) →
    let L := fun ω => orderedRisk μ q (R.p ω) (R.z ω)
    Integrable L R.ν ∧ (∫ ω, L ω ∂R.ν) ≤ C*(modulus μ (1/Real.sqrt B))^2

def knownBounds (B : ℝ) : Set ℝ :=
  {C | 0 ≤ C ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ → ∃ R : Rule, R.covers μ B C}

def commonBounds (B : ℝ) : Set ℝ :=
  {C | 0 ≤ C ∧ ∃ R : Rule, ∀ μ : Measure Gap, IsProbabilityMeasure μ → R.covers μ B C}

def knownSq (B : ℝ) := sInf (knownBounds B)
def commonSq (B : ℝ) := sInf (commonBounds B)

def deterministic (z : Pay) : Rule where
  Ω := Unit
  ν := Measure.dirac ()
  p := fun _ => (plan z).1
  z := fun _ => (plan z).2

theorem deterministic_covers {B C : ℝ} (μ : Measure Gap) [IsProbabilityMeasure μ] {z : Pay}
    (h : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) →
      treeRisk μ q z ≤ C*(modulus μ (1/Real.sqrt B))^2) :
    (deterministic z).covers μ B C := by
  intro q hq hb L
  have he : L = (fun _ => treeRisk μ q z) := by
    funext ω
    exact plan_risk μ hq hb z
  rw [he,integral_const,probReal_univ,one_smul]
  exact ⟨integrable_const _,h q hq hb⟩

theorem common_nonempty {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    commonHi^2 ∈ commonBounds B := by
  refine ⟨sq_nonneg _,deterministic common,fun μ hp => ?_⟩
  let _ := hp
  exact deterministic_covers μ (fun _ hq hb => (window_upper μ hq hb hB hB').2.le)

theorem known_envelope {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    envelope (a B) ∈ knownBounds B := by
  refine ⟨?_,fun μ hp => ⟨deterministic (payments (mass μ (a B))),?_⟩⟩
  · obtain ⟨hl,hh⟩ := slope_range hB hB'
    unfold envelope
    split_ifs <;> linarith
  · let _ := hp
    exact deterministic_covers μ (fun _ hq hb => known_upper hB hB' μ hq hb)

theorem loss_bound {B C : ℝ} (hB : 5 ≤ B) (hB' : B < 6) (R : Rule)
    (d : Gap) (hd : d.val ≤ 1/4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    R.covers (pairLaw d t) B C →
    let L := fun ω => loss t d.val 5 (R.p ω) (R.z ω) []
    Integrable L R.ν ∧ (∫ ω, L ω ∂R.ν) ≤ C*(1-a B*t)^2 := by
  intro h L
  let μ := pairLaw d t
  let X := fun b ω => orderedRisk μ (signKernel b) (R.p ω) (R.z ω)
  have he : L = fun ω => (X true ω + X false ω)/2 := by
    funext ω; exact loss_eq d ht _ _
  have hx (b : Bool) : Integrable (X b) R.ν ∧
      (∫ ω, X b ω ∂R.ν) ≤ C*(1-a B*t)^2 := by
    have hh := h (signKernel b) (by unfold signKernel;fun_prop)
      (fun _ => by cases b <;> norm_num [signKernel])
    rw [←pair_modulus hB hB' d hd ht]
    exact hh
  rw [he,integral_div,integral_add (hx true).1 (hx false).1]
  exact ⟨((hx true).1.add (hx false).1).div_const _,by linarith [(hx true).2,(hx false).2]⟩

theorem common_lower_bound {B C : ℝ} (hB : 5 ≤ B) (hB' : B < 6) (h : C ∈ commonBounds B) :
    envelope (a B) + excess ≤ C := by
  obtain ⟨_,R,hR⟩ := h
  obtain ⟨δ,hd,hu,ht⟩ := randomized_pair.exists
  let d : Gap := ⟨δ,hd,by linarith⟩
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    loss_bound hB hB' R d hu ht (hR _ (pair_probability d ht))
  obtain ⟨t,hm,hl⟩ := ht B hB hB' R.ν R.p R.z
    (hb 0 (by norm_num)).1 (hb (3/5) (by norm_num)).1
  have hi : t ∈ Icc (0:ℝ) 1 := by
    rcases hm with he|he
    · rw [he];norm_num
    · rw [mem_singleton_iff.mp he];norm_num
  have hp : 0 < 1-a B*t := by
    have hh := (slope_range hB hB').2
    linarith only [mul_le_mul_of_nonneg_right hh hi.1,hi.2]
  exact le_of_mul_le_mul_right (hl.trans (hb t hi).2) (sq_pos_of_pos hp)

/-- The uniform gap between the squared coefficients is at least
0.0000071, strictly exceeding the advertised 0.000007. -/
theorem separation {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    knownSq B + 71/10^7 ≤ commonSq B ∧ 7/10^6 < commonSq B - knownSq B := by
  have hk : knownSq B ≤ envelope (a B) :=
    csInf_le ⟨0,fun _ h => h.1⟩ (known_envelope hB hB')
  have hc : envelope (a B) + excess ≤ commonSq B :=
    le_csInf ⟨_,common_nonempty hB hB'⟩ (fun _ h => common_lower_bound hB hB' h)
  exact ⟨(add_le_add_left hk excess).trans hc,by linarith only [hc,hk,excess_gt]⟩

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# Decimal enclosures for the two five-flip minimax coefficients

The lower bounds already hold at the rational budget strictly inside
the window. For the upper bounds the compactness margins persist when
taking suprema over all budgets in [5,6).
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory Set Real
open ThresholdHC.Tier6 (Gap modulus)
attribute [local instance] Rule.space Rule.prob

def K := √(sSup (knownSq '' Ico (5:ℝ) 6))
def U := √(sSup (commonSq '' Ico (5:ℝ) 6))

private theorem witness_slope_lo : slopeLo ≤ a budgetWitness := by
  have hp := Real.sqrt_pos.mpr (by norm_num [budgetWitness] : 0 < budgetWitness)
  have he := Real.sq_sqrt (by norm_num [budgetWitness] : 0 ≤ budgetWitness)
  rw [a,le_sub_comm,div_le_iff₀ hp]
  unfold slopeLo budgetWitness at *
  nlinarith

private theorem scale_le (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-a budgetWitness*t)^2 ≤ (1-slopeLo*t)^2 := by
  have hu := (slope_range budget_range.1 budget_range.2).2
  exact pow_le_pow_left₀ (by linarith only [mul_le_mul_of_nonneg_right hu ht.1,ht.2])
    (sub_le_sub_left (mul_le_mul_of_nonneg_right witness_slope_lo ht.1) _) _

theorem witness_known : knownLo^2 < knownSq budgetWitness := by
  obtain ⟨hl,hu⟩ := budget_range
  have hw : witness ∈ Icc (0:ℝ) 1 := by norm_num [witness]
  obtain ⟨δ,hd,hδ,ht⟩ := ordered_lower.exists
  let d : Gap := ⟨δ,hd,by linarith⟩
  apply lt_of_lt_of_le (b := knownFloor/(1-slopeLo*witness)^2)
  · norm_num [knownFloor,slopeLo,witness,knownLo]
  apply le_csInf ⟨_,known_envelope hl hu⟩
  rintro C ⟨hc,h⟩
  obtain ⟨R,hR⟩ := h (pairLaw d witness) (pair_probability d hw)
  obtain ⟨hi,hb⟩ := loss_bound hl hu R d hδ hw hR
  have h₀ := integral_mono (integrable_const knownFloor) hi
    (fun ω => (ht (R.p ω) (R.z ω)).1.le)
  rw [integral_const,probReal_univ,one_smul] at h₀
  rw [div_le_iff₀ (by norm_num [slopeLo,witness])]
  exact h₀.trans (hb.trans (mul_le_mul_of_nonneg_left (scale_le witness hw) hc))

theorem witness_common : commonLo^2 < commonSq budgetWitness := by
  obtain ⟨hl,hu⟩ := budget_range
  have hm : mixPoint ∈ Icc (0:ℝ) 1 := by norm_num [mixPoint]
  have hw : 0 ≤ mixWeight := by norm_num [mixWeight]
  obtain ⟨δ,hd,hδ,ht⟩ := ordered_lower.exists
  let d : Gap := ⟨δ,hd,by linarith⟩
  apply lt_of_lt_of_le (b := commonFloor/(1+mixWeight*(1-slopeLo*mixPoint)^2))
  · norm_num [commonFloor,slopeLo,mixWeight,mixPoint,commonLo]
  apply le_csInf ⟨_,common_nonempty hl hu⟩
  rintro C ⟨hc,R,hR⟩
  let L := fun t ω => loss t δ 5 (R.p ω) (R.z ω) []
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Integrable (L t) R.ν ∧ (∫ ω, L t ω ∂R.ν) ≤ C*(1-a budgetWitness*t)^2 :=
    loss_bound hl hu R d hδ ht (hR _ (pair_probability d ht))
  obtain ⟨hi,ha⟩ := h 0 (by norm_num)
  obtain ⟨hj,hb⟩ := h mixPoint hm
  have hk : Integrable (fun ω => L 0 ω + mixWeight*L mixPoint ω) R.ν :=
    hi.add (hj.const_mul _)
  have h₀ := integral_mono (integrable_const commonFloor) hk
    (fun ω => (ht (R.p ω) (R.z ω)).2.le)
  rw [integral_const,probReal_univ,one_smul,integral_add hi (hj.const_mul _),integral_const_mul] at h₀
  rw [div_le_iff₀ (by positivity)]
  have he := hb.trans (mul_le_mul_of_nonneg_left (scale_le mixPoint hm) hc)
  linarith only [ha,h₀,mul_le_mul_of_nonneg_left he hw]

private theorem upper :
    ∃ k u : ℝ, k < knownHi^2 ∧ u < commonHi^2 ∧
      ∀ B ∈ Ico (5:ℝ) 6, knownSq B ≤ k ∧ commonSq B ≤ u := by
  obtain ⟨e,he,h⟩ := strict_upper
  let k := max 0 (knownHi^2-e)
  let u := max 0 (commonHi^2-e)
  refine ⟨k,u,max_lt (by norm_num [knownHi]) (by linarith),
    max_lt (by norm_num [commonHi]) (by linarith),?_⟩
  intro B hB
  have hk : k ∈ knownBounds B := by
    refine ⟨le_max_left _ _,fun μ hp => ⟨deterministic (known (mass μ slope)),?_⟩⟩
    let _ := hp
    apply deterministic_covers
    intro q hq hb
    exact (h μ q hq hb B hB.1 hB.2).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hu : u ∈ commonBounds B := by
    refine ⟨le_max_left _ _,deterministic common,fun μ hp => ?_⟩
    let _ := hp
    apply deterministic_covers
    intro q hq hb
    exact (h μ q hq hb B hB.1 hB.2).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  exact ⟨csInf_le ⟨0,fun _ h => h.1⟩ hk,csInf_le ⟨0,fun _ h => h.1⟩ hu⟩

private theorem enclose {f : ℝ → ℝ} {l u m : ℝ} (hu : 0 < u) (hl : l^2 < f budgetWitness)
    (hm : m < u^2) (hb : ∀ B ∈ Ico (5:ℝ) 6, f B ≤ m) :
    l < √(sSup (f '' Ico (5:ℝ) 6)) ∧ √(sSup (f '' Ico (5:ℝ) 6)) < u := by
  have h : m ∈ upperBounds (f '' Ico (5:ℝ) 6) := by
    rintro _ ⟨B,hB,rfl⟩
    exact hb B hB
  have hw : f budgetWitness ∈ f '' Ico (5:ℝ) 6 := ⟨budgetWitness,budget_range,rfl⟩
  exact ⟨lt_sqrt_of_sq_lt (hl.trans_le (le_csSup ⟨m,h⟩ hw)),
    (Real.sqrt_lt' hu).mpr ((csSup_le ⟨_,hw⟩ (fun _ hx => h hx)).trans_lt hm)⟩

/-- Certified strict intervals for both optimization orders. -/
theorem decimal_bounds :
    0.50051400053413317 < K ∧ K < 0.50051400053413318 ∧
    0.50054771533217610 < U ∧ U < 0.50054771533217611 := by
  obtain ⟨k,u,hk,hu,h⟩ := upper
  obtain ⟨hl,hr⟩ := enclose (by norm_num [knownHi] : 0 < knownHi) witness_known hk
    (fun B hB => (h B hB).1)
  have hc := enclose (by norm_num [commonHi] : 0 < commonHi) witness_common hu
    (fun B hB => (h B hB).2)
  change knownLo < K at hl
  change K < knownHi at hr
  change commonLo < U ∧ U < commonHi at hc
  norm_num [knownLo,knownHi,commonLo,commonHi] at hl hr hc ⊢
  exact ⟨hl,hr,hc⟩

end ThresholdHC.SharpConstants.Five.Fixed
end
