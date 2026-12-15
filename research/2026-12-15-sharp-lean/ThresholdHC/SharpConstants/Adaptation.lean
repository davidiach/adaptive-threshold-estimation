import Mathlib
import ThresholdHC.SharpConstants.AdaptFisher

/-!
# Local Bayes risk and Lebesgue density points

The path is parametrized by the sign mean t, with gap parameter a − L t.
The Bayes hypothesis is the local van Trees bound after multiplying by
the budget n and clipping the estimate to the target range of a segment of
radius M / √n. The density of the prior may vary with the segment. Only
its normalization and height bound enter the density point argument.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter Metric
open scoped ENNReal Topology

/-- On each shrinking segment, Y is the clipped loss multiplied by n
and w is the density of the prior. -/
def AdaptBayesLine (R : ℕ → ℝ → ℝ) (I : Set ℝ) (a L κ : ℝ) : Prop :=
  ∀ z ∈ I, ∀ M : ℝ, 0 < M → ∀ᶠ n : ℕ in atTop,
    let u := M / √n
    let B := closedBall z u
    ∃ w Y : ℝ → ℝ, IntegrableOn w B ∧ (∫ t in B, w t) = 1 ∧
      (∀ t ∈ B, 0 ≤ w t ∧ w t ≤ 1/u) ∧
      (∀ t ∈ B, Y t ≤ n * R n t ∧ Y t ≤ M^2) ∧
      IntegrableOn (fun t => Y t * w t) B ∧
      1 / (4 * (κ * (a-L*z+|L| *u)^2 + π^2/M^2)) ≤ ∫ t in B, Y t * w t

private theorem adapt_density_compl {A : Set ℝ} (hA : MeasurableSet A) :
    ∀ᵐ z : ℝ, z ∈ A → Tendsto (fun u => volume.real (Aᶜ ∩ closedBall z u) / u)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hA.compl]
    with z h
  intro hz
  rw [indicator_of_notMem (show z ∉ Aᶜ from not_not.mpr hz)] at h
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul 2
  rw [ENNReal.toReal_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  rw [Function.comp_apply, ENNReal.toReal_div, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by positivity), Measure.real]
  field_simp

private theorem adapt_density_upper {A : Set ℝ} (hA : MeasurableSet A)
    {a L z u c M : ℝ} (_hu : 0 < u) (hc : 0 < c) (hx : 0 < a-L*z-|L| *u)
    {w Y r : ℝ → ℝ} (hw : IntegrableOn w (closedBall z u))
    (hw1 : (∫ t in closedBall z u, w t) = 1)
    (hw2 : ∀ t ∈ closedBall z u, 0 ≤ w t ∧ w t ≤ 1/u)
    (hy : ∀ t ∈ closedBall z u, Y t ≤ r t ∧ Y t ≤ M^2)
    (hi : IntegrableOn (fun t => Y t * w t) (closedBall z u))
    (hr : ∀ t ∈ A, 4*(a-L*t)^2 * r t ≤ c) :
    (∫ t in closedBall z u, Y t * w t) ≤ c/(4*(a-L*z-|L| *u)^2) +
      M^2 * (volume.real (Aᶜ ∩ closedBall z u) / u) := by
  let D := c/(4*(a-L*z-|L| *u)^2)
  let H := Aᶜ.indicator (fun _ => M^2/u)
  have ih : IntegrableOn H (closedBall z u) :=
    (integrableOn_const (C := M^2/u) (by rw [Real.volume_closedBall]; finiteness)).indicator hA.compl
  have hupp : IntegrableOn (fun t => D*w t + H t) (closedBall z u) :=
    (hw.const_mul D).add ih
  refine (setIntegral_mono_on hi hupp measurableSet_closedBall ?_).trans_eq ?_
  · intro t ht
    obtain ⟨hl,hh⟩ := hw2 t ht
    by_cases h : t ∈ A
    · have htz : |t-z| ≤ u := by simpa [Real.dist_eq] using mem_closedBall.mp ht
      have ht' : a-L*z-|L| *u ≤ a-L*t := by
        have hprod : L*(t-z) ≤ |L| * u := (le_abs_self (L*(t-z))).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left htz (abs_nonneg L))
        linarith
      have hden := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le ht' 2) (by norm_num : (0:ℝ) ≤ 4)
      have hr' : r t ≤ D := by
        refine le_trans (b := c/(4*(a-L*t)^2)) ?_
          (div_le_div_of_nonneg_left hc.le (by positivity) hden)
        rw [le_div_iff₀ (by have := hx.trans_le ht'; positivity),mul_comm]
        exact hr t h
      rw [show H t = 0 from indicator_of_notMem (not_not.mpr h) _ , add_zero]
      exact mul_le_mul_of_nonneg_right ((hy t ht).1.trans hr') hl
    · rw [show H t = M^2/u from indicator_of_mem h _]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (by unfold D; positivity) hl))
      exact (mul_le_mul (hy t ht).2 hh hl (sq_nonneg _)).trans_eq (by ring)
  · rw [integral_add (hw.const_mul D) ih, integral_const_mul, hw1, mul_one]
    unfold H D
    rw [setIntegral_indicator hA.compl, setIntegral_const, smul_eq_mul, inter_comm]
    ring

private theorem adapt_density_compare {R : ℕ → ℝ → ℝ} {I : Set ℝ} {a L κ : ℝ}
    (hB : AdaptBayesLine R I a L κ) (hk : 0 < κ)
    {A : Set ℝ} (hA : MeasurableSet A) {z c : ℝ} (hz : z ∈ I) (hx : 0 < a-L*z)
    (hc : 0 < c) (hd : Tendsto (fun u => volume.real (Aᶜ ∩ closedBall z u) / u)
      (𝓝[>] 0) (𝓝 0)) {N : ℕ} (hr : ∀ t ∈ A, ∀ n ≥ N, 4*(a-L*t)^2 * n * R n t ≤ c) :
    1 / κ ≤ c := by
  have hh (M : ℝ) (hM : 0 < M) :
      1 / (4 * (κ * (a-L*z)^2 + π^2/M^2)) ≤ c / (4*(a-L*z)^2) := by
    let u := fun n : ℕ => M/√n
    have hu : Tendsto u atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hpos : ∀ᶠ n in atTop, 0 < u n := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      unfold u
      positivity
    have hu' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu,hpos⟩
    have h₁ := (hu.const_mul |L|).const_add (a-L*z)
    have h₂ := (hu.const_mul |L|).const_sub (a-L*z)
    rw [mul_zero,add_zero] at h₁
    rw [mul_zero,sub_zero] at h₂
    have hlo := (tendsto_const_nhds (x := (1:ℝ))).div
      ((((h₁.pow 2).const_mul κ).add_const (π^2/M^2)).const_mul 4) (by positivity)
    have hhi := ((tendsto_const_nhds (x := c)).div
      ((h₂.pow 2).const_mul 4) (by positivity)).add ((hd.comp hu').const_mul (M^2))
    rw [mul_zero, add_zero] at hhi
    refine le_of_tendsto_of_tendsto hlo hhi ?_
    filter_upwards [hB z hz M hM, eventually_ge_atTop N, hpos,
      h₂.eventually (lt_mem_nhds hx)] with n h hn hp hxr
    obtain ⟨w,Y,hw,hw1,hw2,hy,hi,hl⟩ := h
    exact hl.trans (adapt_density_upper hA hp hc hxr (r := fun t => n * R n t)
      hw hw1 hw2 hy hi (fun t ht => by rw [← mul_assoc]; exact hr t ht n hn))
  have hl := ((tendsto_const_nhds (x := π^2)).div_atTop
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))).const_add (κ*(a-L*z)^2)
  rw [add_zero] at hl
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).div (hl.const_mul 4) (by positivity)
  have he := le_of_tendsto hlim ((eventually_gt_atTop (0:ℝ)).mono hh)
  field_simp at he ⊢
  linarith

/-- Along a line, every strict lower threshold is exceeded infinitely often
at almost every parameter value. This formulation also covers an infinite
upper limit of the normalized risk. -/
theorem adapt_density_line {R : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (R n))
    {I : Set ℝ} {a L κ : ℝ} (hk : 0 < κ) (hx : ∀ z ∈ I, 0 < a-L*z)
    (hB : AdaptBayesLine R I a L κ) :
    ∀ᵐ z : ℝ, z ∈ I → ∀ c : ℝ, c < 1 / κ →
      ∃ᶠ n : ℕ in atTop, c < 4*(a-L*z)^2 * n * R n z := by
  let A (q : ℚ) (N : ℕ) := {t : ℝ | ∀ n ≥ N, 4*(a-L*t)^2 * n * R n t ≤ q}
  have hA (q : ℚ) (N : ℕ) : MeasurableSet (A q N) := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  have hall := ae_all_iff.mpr fun q => ae_all_iff.mpr fun N => adapt_density_compl (hA q N)
  filter_upwards [hall] with z h
  intro hz c hc
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (max_lt hc (by positivity : 0 < 1 / κ))
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (not_frequently.mp hf)
  have he : z ∈ A q N := fun n hn =>
    (le_of_not_gt (hN n hn)).trans ((le_max_left _ _).trans hq₁.le)
  exact hq₂.not_ge (adapt_density_compare hB hk (hA q N) hz (hx z hz)
    (lt_of_le_of_lt (le_max_right _ _) hq₁) (h q N he) (N := N) (fun _ ht => ht))

end ThresholdHC.SharpConstants
end

/-!
# From local Bayes bounds to almost-everywhere nonadaptation

We change from the coordinates (intercept, sign mean) to (drift, sign
mean) by a shear. Fubini in both directions reduces the measure argument
to translation invariance of one-dimensional Lebesgue measure.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Filter Metric
open scoped Topology

private theorem adapt_shear {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) (L : ℝ)
    (h : ∀ a : ℝ, ∀ᵐ t : ℝ, (a-L*t,t) ∉ S) :
    ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, (x,t) ∉ S := by
  have hm : Measurable (fun p : ℝ × ℝ => (p.1-L*p.2,p.2)) := by fun_prop
  have hh : ∀ᵐ t : ℝ, ∀ᵐ a : ℝ, (a-L*t,t) ∉ S :=
    (Measure.ae_ae_comm (p := fun a t => (a-L*t,t) ∉ S) (hm hs.compl)).mp (ae_of_all _ h)
  refine (Measure.ae_ae_comm (p := fun x t => (x,t) ∉ S) hs.compl).mpr ?_
  filter_upwards [hh] with t ht
  simpa only [add_sub_cancel_right] using
    (measurePreserving_add_right volume (L*t)).quasiMeasurePreserving.ae ht

theorem adapt_density_plane {R : ℕ → ℝ → ℝ → ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (R n))) {I J : Set ℝ}
    (hi : MeasurableSet I) (hj : MeasurableSet J) (hx : ∀ x ∈ I, 0 < x)
    {L κ : ℝ} (hk : 0 < κ)
    (hB : ∀ a, AdaptBayesLine (fun n t => R n (a-L*t) t) {t | a-L*t ∈ I ∧ t ∈ J} a L κ) :
    ∀ᵐ x : ℝ, x ∈ I → ∀ᵐ t : ℝ, t ∈ J → ∀ c : ℝ, c < 1 / κ →
      ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  let A (q : ℚ) (N : ℕ) := (I ×ˢ J) ∩
    {p : ℝ × ℝ | ∀ n ≥ N, 4*p.1^2 * n * R n p.1 p.2 ≤ q}
  have hA (q : ℚ) (N : ℕ) : MeasurableSet (A q N) := by
    refine (hi.prod hj).inter ?_
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le ?_ measurable_const
    exact Measurable.mul (by fun_prop) (hm n)
  have he (q : ℚ) (N : ℕ) : ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, (x,t) ∉ A q N ∨ 1/κ ≤ q := by
    by_cases hq : (q:ℝ) < 1/κ
    · suffices ∀ᵐ x : ℝ, ∀ᵐ t : ℝ, (x,t) ∉ A q N from
        this.mono fun _ h => h.mono fun _ h' => Or.inl h'
      refine adapt_shear (hA q N) L (fun a => ?_)
      have hf := adapt_density_line (I := {t | a-L*t ∈ I ∧ t ∈ J}) (a := a) (L := L)
        (fun n => (hm n).comp (by fun_prop : Measurable (fun t : ℝ => (a-L*t,t))))
        hk (fun _ hz => hx _ hz.1) (hB a)
      filter_upwards [hf] with t ht
      intro h
      obtain ⟨n,hn,hh⟩ := frequently_atTop.mp (ht h.1 q hq) N
      exact hh.not_ge (h.2 n hn)
    · exact ae_of_all _ fun _ => ae_of_all _ fun _ => Or.inr (not_lt.mp hq)
  have hall := ae_all_iff.mpr fun q => ae_all_iff.mpr fun N => he q N
  filter_upwards [hall] with x hx'
  intro hxi
  have hrow := ae_all_iff.mpr fun q => ae_all_iff.mpr fun N => hx' q N
  filter_upwards [hrow] with t ht
  intro htj c hc
  obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hc
  by_contra hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hf)
  exact (ht q N).resolve_right hq₂.not_ge
    ⟨⟨hxi,htj⟩,fun n hn => (le_of_not_gt (hN n hn)).trans hq₁.le⟩

private theorem adapt_ae_local (p : ℝ → Prop)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, ∃ U ∈ 𝓝 x, ∀ᵐ y : ℝ, y ∈ U → p y) :
    ∀ᵐ y : ℝ, y ∈ Ioo (0:ℝ) 1 → p y := by
  choose U hu hU using h
  have hc : IsLindelof (Ioo (0:ℝ) 1) := IsLindelof.of_coe
  obtain ⟨S,hS,hsub⟩ := hc.elim_nhds_subcover' U hu
  have he := (ae_ball_iff (μ := volume) hS).mpr fun x _ => hU x x.2
  filter_upwards [he] with y hy
  intro h₁
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hsub h₁)
  exact hy x hx hxy

variable {R : ℕ → ℝ → ℝ → ℝ} (hm : ∀ n, Measurable (Function.uncurry (R n)))
    (hB : ∀ {I J : Set ℝ} {L κ : ℝ}, IsOpen I → IsOpen J →
      I ⊆ Ioo (0:ℝ) 1 → J ⊆ Ioo (-1:ℝ) 1 → 0 < L → 0 < κ → κ < 1 →
      (∀ x ∈ I, ∀ b ∈ J, ∀ s : ℤ, adaptFisher x b L s < κ) →
      ∀ a, AdaptBayesLine (fun n t => R n (a-L*t) t) {t | a-L*t ∈ I ∧ t ∈ J} a L κ)

include hm hB

/-- Under the local Bayes bound, almost every drift has a nonempty open
set of sign means with a uniform strict asymptotic loss. The threshold
is exceeded infinitely often, so divergent normalized risks are included. -/
theorem adapt_strict_ae :
    ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → ∃ J : Set ℝ, IsOpen J ∧ J.Nonempty ∧
      J ⊆ Ioo (-1:ℝ) 1 ∧ ∃ c : ℝ, 1 < c ∧
      ∀ᵐ t : ℝ, t ∈ J → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  refine adapt_ae_local _ ?_
  intro x hx
  obtain ⟨b,L,κ,ε,hb,hb',hL,hκ,hκ',hε,hh⟩ := adaptFisher_strict hx.1 hx.2
  let I := ball x ε ∩ Ioo (0:ℝ) 1
  let J := ball b ε ∩ Ioo (-1:ℝ) 1
  have hi : IsOpen I := isOpen_ball.inter isOpen_Ioo
  have hj : IsOpen J := isOpen_ball.inter isOpen_Ioo
  have hmJ : J.Nonempty := ⟨b,mem_ball_self hε,by linarith,hb'⟩
  have ht : ∀ y ∈ I, ∀ t ∈ J, ∀ s : ℤ, adaptFisher y t L s < κ :=
    fun y hy t ht => hh y t (by simpa [Real.dist_eq] using mem_ball.mp hy.1)
      (by simpa [Real.dist_eq] using mem_ball.mp ht.1)
  have he := adapt_density_plane hm hi.measurableSet hj.measurableSet
    (fun _ hy => hy.2.1) hκ (hB hi hj inter_subset_right inter_subset_right hL hκ hκ' ht)
  obtain ⟨c,hc,hc'⟩ := exists_between (one_lt_one_div hκ hκ')
  refine ⟨I,hi.mem_nhds ⟨mem_ball_self hε,hx⟩,?_⟩
  filter_upwards [he] with y hy
  intro hy'
  refine ⟨J,hj,hmJ,inter_subset_right,c,hc,?_⟩
  filter_upwards [hy hy'] with t ht'
  exact fun htj => ht' htj c hc'

/-- The factor 25/24 holds for almost every pair in the explicit rectangle
about drift 4/5 and sign mean 17/100, under the local Bayes bound. -/
theorem adapt_quantitative_ae :
    ∀ᵐ x : ℝ, |x-4/5| < 1/100000 → ∀ᵐ t : ℝ, |t-17/100| < 1/100000 →
      ∀ c : ℝ, c < 25/24 → ∃ᶠ n : ℕ in atTop, c < 4*x^2*n*R n x t := by
  let I := {x : ℝ | |x-4/5| < 1/100000}
  let J := {t : ℝ | |t-17/100| < 1/100000}
  have hi : IsOpen I := isOpen_lt (by fun_prop) continuous_const
  have hj : IsOpen J := isOpen_lt (by fun_prop) continuous_const
  have hx : I ⊆ Ioo (0:ℝ) 1 := by
    intro x h
    obtain ⟨hl,hu⟩ := abs_lt.mp (show |x-4/5| < 1/100000 from h)
    constructor <;> linarith
  have ht : J ⊆ Ioo (-1:ℝ) 1 := by
    intro t h
    obtain ⟨hl,hu⟩ := abs_lt.mp (show |t-17/100| < 1/100000 from h)
    constructor <;> linarith
  have he := adapt_density_plane hm hi.measurableSet hj.measurableSet
    (fun _ hy => (hx hy).1) (by norm_num : (0:ℝ) < 24/25)
    (hB hi hj hx ht (by norm_num : (0:ℝ) < 7/50) (by norm_num) (by norm_num)
      (fun _ hy _ ht' => adaptFisher_rectangle hy ht'))
  rw [show (1:ℝ)/(24/25) = 25/24 by norm_num] at he
  exact he

end ThresholdHC.SharpConstants
end
