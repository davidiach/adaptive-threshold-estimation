import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
import ThresholdHC.SharpConstants.AdaptBayes
import ThresholdHC.SharpConstants.AdaptExperiment
import ThresholdHC.SharpConstants.AdaptLikelihood
import ThresholdHC.SharpConstants.Adaptation
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Information

/-!
# Segment clipping for a uniform risk approximation

The interval of target values has width u. Clipping every terminal
estimate to this interval controls the loss off the good set. Taking the
approximation error to zero leaves the same local Bayes bound.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set

private theorem adapt_clip_point {z u t : ℝ} (ht : t ∈ Icc (z-u) (z+u)) (X : ℝ) :
    let Y := max ((1+z-u)/2) (min ((1+z+u)/2) X)
    (Y - (1+t)/2)^2 ≤ (X - (1+t)/2)^2 ∧ (Y - (1+t)/2)^2 ≤ u^2 := by
  intro Y
  have ha : (1+z-u)/2 ≤ (1+t)/2 := by linarith [ht.1]
  have hb : (1+t)/2 ≤ (1+z+u)/2 := by linarith [ht.2]
  constructor
  · rw [sq_le_sq,abs_le]
    have h₁ := le_abs_self (X - (1+t)/2)
    have h₂ := neg_le_abs (X - (1+t)/2)
    constructor
    · rw [le_sub_iff_add_le]
      exact le_max_of_le_right (le_min (by linarith [abs_nonneg (X - (1+t)/2)]) (by linarith))
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith [abs_nonneg (X - (1+t)/2)]) (min_le_of_right_le (by linarith))
  · have hl : (1+z-u)/2 ≤ Y := le_max_left _ _
    have hu : Y ≤ (1+z+u)/2 := max_le (ha.trans hb) (min_le_left _ _)
    rw [sq_le_sq, abs_of_nonneg (show 0 ≤ u by linarith [ht.1,ht.2]),abs_le]
    constructor <;> linarith

theorem adapt_clip_sum {W : Type*} [Fintype W] {P X : W → ℝ} {z u t r ε : ℝ}
    (ht : t ∈ Icc (z-u) (z+u)) (he : 0 < ε) (hp : ∀ w, 0 ≤ P w)
    (hm : ∑ w, P w = 1) (hr : (∑ w, P w * (X w - (1+t)/2)^2) ≤ r + ε) :
    let Y := fun w => max ((1+z-u)/2) (min ((1+z+u)/2) (X w))
    (∑ w, P w * (Y w - (1+t)/2)^2) ≤ min r (u^2) + ε := by
  intro Y
  rw [← min_add_add_right]
  refine le_min ?_ ?_
  · exact (Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (adapt_clip_point ht (X w)).1 (hp w)).trans hr
  · refine (Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (adapt_clip_point ht (X w)).2 (hp w)).trans ?_
    rw [← Finset.sum_mul,hm,one_mul]
    exact le_add_of_nonneg_right he.le

theorem adapt_local_approx {R : ℝ → ℝ} (hm : Measurable R) {z u D : ℝ} (hu : 0 < u)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ → ℝ, Continuous Y ∧
      (∀ t ∈ Icc (z-u) (z+u), 0 ≤ Y t ∧ Y t ≤ min (R t) (u^2) + ε) ∧
      D ≤ ∫ t in Icc (z-u) (z+u), Y t * (cos (π/(2*u)*(t-z))^2/u)) :
    ∃ Y : ℝ → ℝ, IntegrableOn Y (Icc (z-u) (z+u)) ∧
      (∀ t ∈ Icc (z-u) (z+u), Y t ≤ R t ∧ Y t ≤ u^2) ∧
      D ≤ ∫ t in Icc (z-u) (z+u), Y t * (cos (π/(2*u)*(t-z))^2/u) := by
  let I := Icc (z-u) (z+u)
  let Y := fun t => min (R t) (u^2)
  let w := fun t => cos (π/(2*u)*(t-z))^2/u
  have hc : Continuous w := by unfold w; fun_prop
  have hw : IntegrableOn w I := hc.integrableOn_Icc
  have h₀ (t : ℝ) (ht : t ∈ I) : 0 ≤ Y t := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨_,_,hh,_⟩ := h ε hε
    exact (hh t ht).1.trans (hh t ht).2
  have hi : IntegrableOn Y I := by
    refine (integrableOn_const (C := u^2) isCompact_Icc.measure_lt_top.ne).mono'
      (hm.min measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (h₀ _ ht)]
    exact min_le_right _ _
  have hiw : IntegrableOn (fun t => Y t*w t) I := by
    refine (hw.const_mul (u^2)).mono' (hi.aestronglyMeasurable.mul
      hw.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have hh : 0 ≤ w t := by unfold w; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h₀ _ ht) hh)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hh
  refine ⟨Y,hi,fun _ _ => ⟨min_le_left _ _,min_le_right _ _⟩,le_of_forall_pos_le_add ?_⟩
  intro ε hε
  obtain ⟨F,hF,hF',hD⟩ := h ε hε
  have hl : (∫ t in I, F t*w t) ≤ ∫ t in I, (Y t*w t + ε*w t) := by
    refine setIntegral_mono_on (hF.mul hc).integrableOn_Icc
      (hiw.add (hw.const_mul ε)) measurableSet_Icc ?_
    intro t ht
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hF' t ht).2 (by unfold w; positivity)
  have he : (∫ t in I, w t) = 1 := by
    unfold I w
    rw [integral_div,adapt_cos_integral hu (by positivity) (by field_simp),div_self hu.ne']
  rw [integral_add hiw (hw.const_mul _),integral_const_mul,he,mul_one] at hl
  exact hD.trans hl

end ThresholdHC.SharpConstants
end

/-!
# Common policies for unknown homogeneous gaps

Uniform finite approximations are required across all drift and sign
parameters. In particular the tree and its terminal estimates cannot
depend on either parameter.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory

/-- A measurable sequence of squared-risk bounds admitting finite randomized
adaptive approximations with the indicated expected budgets. -/
def AdaptApproximableRisk (R : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable (Function.uncurry (R n))) ∧
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m l : ℕ) (q X : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ),
      SamplingTree q N K b 1 0 0 Finset.univ ∧
      ∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
        let P := fun w => q w * ∏ j, adaptWord x t (N w j) (K w j)
        (∑ w, P w * (∑ j, (N w j : ℝ))) ≤ n ∧
        (∑ w, P w * (X w - (1+t)/2)^2) ≤ R n x t + ε

end ThresholdHC.SharpConstants
end

/-!
# Finite uniform approximations to a pointwise risk

There is no measurability requirement on the proposed upper bound.
One and the same finite policy has to work at all parameter pairs.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

def AdaptPointwiseRisk (R : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
    ∃ (m l : ℕ) (q X : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ),
      SamplingTree q N K b 1 0 0 Finset.univ ∧
      ∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
        let P := fun w => q w * ∏ j, adaptWord x t (N w j) (K w j)
        (∑ w, P w * (∑ j, (N w j : ℝ))) ≤ n ∧
        (∑ w, P w * (X w - (1+t)/2)^2) ≤ R n x t + ε

end ThresholdHC.SharpConstants
end

/-!
# Unknown gap size prevents exact adaptation

A uniformly approximable family uses a common finite randomized policy at
each requested accuracy, irrespective of the sign mean and drift. The
van Trees estimate is applied only to these finite approximations. The
approximation error disappears before the density argument is invoked.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter

variable {R : ℕ → ℝ → ℝ → ℝ} (hR : AdaptApproximableRisk R)

include hR

theorem adapt_bayes_line {I J : Set ℝ} {L κ : ℝ} (hi : IsOpen I) (hj : IsOpen J)
    (hi' : I ⊆ Ioo (0:ℝ) 1) (hj' : J ⊆ Ioo (-1:ℝ) 1) (_hL : 0 < L)
    (hk : 0 < κ) (_hk' : κ < 1)
    (hf : ∀ x ∈ I, ∀ b ∈ J, ∀ s : ℤ, adaptFisher x b L s < κ) (a : ℝ) :
    AdaptBayesLine (fun n t => R n (a-L*t) t) {t | a-L*t ∈ I ∧ t ∈ J} a L κ := by
  refine adapt_bayes_of_local
    ((hi.preimage (show Continuous (fun t => a-L*t) by fun_prop)).inter hj) ?_
  intro n hn z u hu hsub
  have hm : Measurable (fun t => R n (a-L*t) t) :=
    (hR.1 n).comp (show Measurable (fun t => (a-L*t,t)) by fun_prop)
  refine adapt_local_approx hm hu (fun ε hε => ?_)
  obtain ⟨m,l,q,X,N,K,b,tree,hr⟩ := hR.2 n hn ε hε
  let P (t : ℝ) (w : Fin m) := q w * ∏ j, adaptWord (a-L*t) t (N w j) (K w j)
  let Y := fun w => max ((1+z-u)/2) (min ((1+z+u)/2) (X w))
  have hx (t : ℝ) (ht : t ∈ Icc (z-u) (z+u)) :
      0 < a-L*t ∧ a-L*t < 1 ∧ |t| < 1 := by
    obtain ⟨h₁,h₂⟩ := hsub ht
    exact ⟨(hi' h₁).1,(hi' h₁).2,abs_lt.mpr (hj' h₂)⟩
  have hh (t : ℝ) (ht : t ∈ Icc (z-u) (z+u)) :=
    hr (a-L*t) t (hx t ht).1 (hx t ht).2.1 (hx t ht).2.2
  refine ⟨fun t => ∑ w, P t w * (Y w - (1+t)/2)^2, by unfold P; fun_prop, ?_, ?_⟩
  · intro t ht
    obtain ⟨hp,hs⟩ := tree.adapt_prob (hx t ht).1 (hx t ht).2.1 (hx t ht).2.2
    exact ⟨Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _),
      adapt_clip_sum ht hε hp hs (hh t ht).2⟩
  · refine tree.adapt_finite Y a L κ z u n hu hk.le (Nat.cast_nonneg _)
      (fun t ht => hx t (Ioo_subset_Icc_self ht)) ?_ (fun t ht => (hh t (Ioo_subset_Icc_self ht)).1)
    intro t ht s
    obtain ⟨h₁,h₂⟩ := hsub (Ioo_subset_Icc_self ht)
    exact (hf _ h₁ _ h₂ s).le

/-- Almost every interior drift has a nonempty open set of sign means
where a common strictly suboptimal threshold is crossed infinitely often
at almost every parameter value. -/
theorem adapt_unknown_gap :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧
      J ⊆ Ioo (-1:ℝ) 1 ∧ ∃ c : ℝ, 1 < c ∧
      ∀ᵐ t : ℝ, t ∈ J → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t :=
  adapt_strict_ae hR.1 (adapt_bayes_line hR)

/-- The quantitative loss factor is 25/24 on the indicated neighborhood,
in the sense of an almost-everywhere lower bound on the limit superior. -/
theorem adapt_unknown_gap_quantitative :
    ∀ᵐ x : ℝ, |x-4/5| < 1/100000 → ∀ᵐ t : ℝ, |t-17/100| < 1/100000 →
      ∀ c : ℝ, c < 25/24 → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t :=
  adapt_quantitative_ae hR.1 (adapt_bayes_line hR)

end ThresholdHC.SharpConstants
end

/-!
# Measurable risks of selected finite policies

Select a policy within 1/n² of the pointwise upper bound for budget n.
The actual risk of this policy is a finite sum of continuous functions.
Its normalized approximation error vanishes at every admissible pair.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Filter
open scoped Topology

theorem adapt_pointwise_reduce {R : ℕ → ℝ → ℝ → ℝ} (hR : AdaptPointwiseRisk R) :
    ∃ S, AdaptApproximableRisk S ∧ ∀ n : ℕ, 0 < n → ∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
      S n x t ≤ R n x t + 1/(n:ℝ)^2 := by
  choose m l q X N K b h using fun n : ℕ =>
    hR (n+1) (Nat.succ_pos _) (1/((n+1:ℕ):ℝ)^2) (by positivity)
  let T (n : ℕ) (x t : ℝ) :=
    ∑ w, (q n w * ∏ j, adaptWord x t (N n w j) (K n w j)) * (X n w - (1+t)/2)^2
  let S := fun n : ℕ => T (n-1)
  have hc (n : ℕ) : Continuous (Function.uncurry (T n)) := by
    unfold Function.uncurry T
    fun_prop
  refine ⟨S, ⟨fun n => (hc (n-1)).measurable, ?_⟩, ?_⟩
  · intro n hn ε hε
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨m n,l n,q n,X n,N n,K n,b n,(h n).1,?_⟩
      intro x t hx hx' ht
      exact ⟨((h n).2 x t hx hx' ht).1, le_add_of_nonneg_right hε.le⟩
  · intro n hn x t hx hx' ht
    cases n with
    | zero => omega
    | succ n => exact ((h n).2 x t hx hx' ht).2

theorem adapt_pointwise_transfer {R S : ℕ → ℝ → ℝ → ℝ}
    (h : ∀ n : ℕ, 0 < n → ∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
      S n x t ≤ R n x t + 1/(n:ℝ)^2)
    {x t c d : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ht : |t| < 1) (hc : c < d)
    (hf : ∃ᶠ n : ℕ in atTop, d < 4*x^2*n*S n x t) :
    ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  have he : Tendsto (fun n : ℕ => 4*x^2/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine (hf.and_eventually ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds (sub_pos.mpr hc))))).mono ?_
  rintro n ⟨hl,hn,hu⟩
  have hd := mul_le_mul_of_nonneg_left (h n hn x t hx.1 hx.2 ht)
    (show (0:ℝ) ≤ 4*x^2*n by positivity)
  rw [mul_add, show 4*x^2*n*(1/(n:ℝ)^2) = 4*x^2/n by field_simp] at hd
  linarith

end ThresholdHC.SharpConstants
end

/-!
# Unknown common gap with unbounded stopping times

The leaf map, seed probabilities, action tree and output kernels are
shared by every parameter pair. A procedure may use a different sample
space for each budget. No regularity is imposed on the risk surface.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset

def AdaptStoppedRisk (R : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ℝ → ℝ → Measure Ω)
      (T : Ω → ℕ) (X : Ω → ℝ),
    Measurable T ∧ Measurable X ∧
    (∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
      let P := ν x t
      IsProbabilityMeasure P ∧ Integrable (fun ω => (T ω:ℝ)) P ∧
      Integrable (fun ω => (X ω-(1+t)/2)^2) P ∧
      (∫ ω, (T ω:ℝ) ∂P) ≤ n ∧ (∫ ω, (X ω-(1+t)/2)^2 ∂P) ≤ R n x t) ∧
    ∀ M : ℕ, 0 < M →
    ∃ (m l : ℕ) (q : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ)
        (leaf : Ω → Fin m) (Y : Fin m → Measure ℝ),
      SamplingTree q N K b 1 0 0 univ ∧ Measurable leaf ∧
      ∀ x t : ℝ, 0 < x → x < 1 → |t| < 1 →
        let C := fun w => ∑ i, (N w i:ℝ)
        (∀ᵐ ω ∂ν x t, C (leaf ω) = min (T ω:ℝ) (M:ℝ)) ∧
        ∀ w, let A := {ω | leaf ω = w}
             (ν x t).real A = q w*∏ j, adaptWord x t (N w j) (K w j) ∧
             (C w < M → ((ν x t).restrict A).map X = (ν x t A) • Y w)

theorem AdaptStoppedRisk.approx {R : ℕ → ℝ → ℝ → ℝ}
    (h : AdaptStoppedRisk R) : AdaptPointwiseRisk R := by
  intro n hn ε hε
  obtain ⟨Ω,ms,ν,T,X,_,hX,hbudget,hpre⟩ := h n hn
  obtain ⟨M,hM⟩ := exists_nat_gt ((n:ℝ)/(4*ε))
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  have he : (n:ℝ)/(4*M) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 4*ε)).mp hM]
  obtain ⟨m,l,q,N,K,b,leaf,Y,tree,hl,ha⟩ := hpre M (by exact_mod_cast hm)
  let C := fun w => ∑ i, (N w i:ℝ)
  let Z := fun w => if C w < M then (∫ y, y ∂Y w) else 1/2
  refine ⟨m,l,q,Z,N,K,b,tree,?_⟩
  intro x t hx hx' ht P
  obtain ⟨hν,hw,hr,hwb,hrb⟩ := hbudget x t hx hx' ht
  obtain ⟨hc,hy⟩ := ha x t hx hx' ht
  have hθ : (1+t)/2 ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [(abs_lt.mp ht).1,(abs_lt.mp ht).2]
  have hh := prefix_truncation (ν := ν x t) leaf hl X hX T C Y M hm hc
    (fun w => (hy w).2) ((1+t)/2) hθ n (R n x t) hw hr hwb hrb
    (by intro w; unfold C; positivity)
  have heq (w) : P w = (ν x t).real {ω | leaf ω = w} := (hy w).1.symm
  simp_rw [heq]
  exact ⟨hh.1, hh.2.trans (add_le_add le_rfl he)⟩

end ThresholdHC.SharpConstants
end

/-!
# Almost-everywhere nonadaptation for pointwise risk bounds

Apply the measurable theorem to the selected finite policies and lose
an arbitrarily small amount from each strict threshold. The final
formulations take the upper limit in the extended nonnegative reals
so that a divergent normalized risk is included.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Filter
open scoped ENNReal

variable {R : ℕ → ℝ → ℝ → ℝ} (hR : AdaptPointwiseRisk R)
include hR

theorem adapt_pointwise_unknown_gap :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧
      J ⊆ Ioo (-1:ℝ) 1 ∧ ∃ c : ℝ, 1 < c ∧
      ∀ᵐ t : ℝ, t ∈ J → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  obtain ⟨S,hS,h⟩ := adapt_pointwise_reduce hR
  filter_upwards [adapt_unknown_gap hS] with x hx
  intro hi
  obtain ⟨J,hj,hj',hu,d,hd,hf⟩ := hx hi
  obtain ⟨c,hc,hc'⟩ := exists_between hd
  refine ⟨J,hj,hj',hu,c,hc,?_⟩
  filter_upwards [hf] with t ht
  intro ht'
  exact adapt_pointwise_transfer h hi (abs_lt.mpr (hu ht')) hc' (ht ht')

theorem adapt_pointwise_unknown_gap_quantitative :
    ∀ᵐ x : ℝ, |x-4/5| < 1/100000 → ∀ᵐ t : ℝ, |t-17/100| < 1/100000 →
      ∀ c : ℝ, c < 25/24 → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  obtain ⟨S,hS,h⟩ := adapt_pointwise_reduce hR
  filter_upwards [adapt_unknown_gap_quantitative hS] with x hx
  intro hi
  filter_upwards [hx hi] with t ht
  intro ht' c hc
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  refine adapt_pointwise_transfer h ?_ ?_ hcd (ht ht' d hd)
  · obtain ⟨hl,hu⟩ := abs_lt.mp hi
    constructor <;> linarith
  · obtain ⟨hl,hu⟩ := abs_lt.mp ht'
    rw [abs_lt]
    constructor <;> linarith

theorem adapt_pointwise_limsup :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 →
      1 < ⨆ t ∈ Ioo (-1:ℝ) 1, limsup (fun n : ℕ => ENNReal.ofReal (4*x^2*n*R n x t)) atTop := by
  filter_upwards [adapt_pointwise_unknown_gap hR] with x hx
  intro hi
  obtain ⟨J,hj,hj',hu,c,hc,hf⟩ := hx hi
  obtain ⟨t,ht,ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hj.measure_pos volume hj').ne' (ae_restrict_of_ae hf)
  refine lt_of_lt_of_le ?_ (le_iSup₂_of_le t (hu ht) (le_refl _))
  have hl : (1:ℝ≥0∞) < ENNReal.ofReal c := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hc
  exact hl.trans_le (le_limsup_of_frequently_le
    ((ht' ht).mono (fun n hn => ENNReal.ofReal_le_ofReal hn.le)))

theorem adapt_pointwise_limsup_quantitative :
    ∀ᵐ x : ℝ, |x-4/5| < 1/100000 → ∀ᵐ t : ℝ, |t-17/100| < 1/100000 →
      ENNReal.ofReal (25/24) ≤ limsup (fun n : ℕ => ENNReal.ofReal (4*x^2*n*R n x t)) atTop := by
  filter_upwards [adapt_pointwise_unknown_gap_quantitative hR] with x hx
  intro hi
  filter_upwards [hx hi] with t ht
  intro ht'
  refine (le_limsup_iff (by isBoundedDefault) (by isBoundedDefault)).mpr ?_
  intro c hc
  have hc' := hc.trans_le le_top
  exact (ht ht' c.toReal ((ENNReal.lt_ofReal_iff_toReal_lt hc'.ne).mp hc)).mono
    (fun n hn => (ENNReal.lt_ofReal_iff_toReal_lt hc'.ne).mpr hn)

end ThresholdHC.SharpConstants
end
