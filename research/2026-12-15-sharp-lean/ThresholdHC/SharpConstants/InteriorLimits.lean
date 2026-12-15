import ThresholdHC.SharpConstants.BalanceLimit
import ThresholdHC.SharpConstants.CompletedCLT
import ThresholdHC.SharpConstants.HeatUpper
import ThresholdHC.SharpConstants.NormalMoment

/-!
# Second moments of the normalized clipped estimator

The clipped score is bounded at every fixed budget. Positivity of the
normalizer is needed only eventually, when applying the risk upper bound.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter ProbabilityTheory
open scoped Topology

theorem clipped_moments {A : Type*} [MeasurableSpace A] {ι : Type*} {l : Filter ι}
    {P : ι → Measure A} [∀ i, IsProbabilityMeasure (P i)]
    {X : ι → A → ℝ} {r : ι → ℝ} {θ v : ℝ} (hv : 0 ≤ v)
    (h : TendstoInDistribution (fun i ω => (max 0 (min 1 (X i ω + 1/2)) - θ) / r i)
      l id P (gaussianReal 0 v.toNNReal))
    (hr : ∀ᶠ i in l, 0 < r i)
    (hU : ∀ L : ℝ, v < L → ∀ᶠ i in l,
      (∫ ω, (max 0 (min 1 (X i ω + 1/2)) - θ) ^ 2 ∂P i) ≤ L*(r i)^2) :
    Tendsto (fun i => (∫ ω, (max 0 (min 1 (X i ω + 1/2)) - θ)^2 ∂P i) / (r i)^2)
      l (𝓝 v) := by
  let Y := fun i ω => (max 0 (min 1 (X i ω + 1/2)) - θ) / r i
  have hI : ∀ᶠ i in l, Integrable (fun ω => (Y i ω)^2) (P i) := by
    refine Eventually.of_forall fun i => ?_
    have hm : AEMeasurable (Y i) (P i) := h.forall_aemeasurable i
    refine (integrable_const (((1+|θ|)/r i)^2)).mono'
      (hm.aestronglyMeasurable.pow 2) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_div, abs_div,
      abs_of_nonneg (by positivity : 0 ≤ 1 + |θ|)]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left ?_ _)) (abs_nonneg _)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hu (ε : ℝ) (hε : v < ε) : ∀ᶠ i in l, (∫ ω, (Y i ω)^2 ∂P i) < ε := by
    obtain ⟨L,hL,hL'⟩ := exists_between hε
    filter_upwards [hr, hU L hL] with i hi hi'
    simp only [Y,div_pow,integral_div]
    exact ((div_le_iff₀ (sq_pos_of_pos hi)).mpr hi').trans_lt hL'
  simpa only [div_pow,integral_div] using second_moment_of_normal_limit hv h hI hu

/-- Convert the squared bias on the deterministic cap scale to the
signed bias on the modulus scale used in the distributional limit. -/
theorem clipped_bias {ι : Type*} {l : Filter ι} {b : ι → ℕ} {s w e : ι → ℝ}
    (hw : Tendsto (fun i => √(b i:ℝ) * w i / s i) l (𝓝 1))
    (hb : Tendsto (fun i => b i * (e i)^2 / (s i)^2) l (𝓝 0)) :
    Tendsto (fun i => e i / w i) l (𝓝 0) := by
  have hh := (hb.div (hw.pow 2) (by norm_num)).sqrt
  rw [zero_div, Real.sqrt_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine hh.congr' ?_
  filter_upwards [hw.eventually (lt_mem_nhds zero_lt_one)] with i hi
  have h₁ : (b i:ℝ) ≠ 0 := by intro h; simp [h] at hi
  have h₂ : s i ≠ 0 := by intro h; simp [h] at hi
  rw [Pi.div_apply, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    div_div_div_cancel_right₀ (pow_ne_zero 2 h₂), mul_div_mul_left _ _ h₁,
    ← div_pow, Real.sqrt_sq_eq_abs]
  rfl

end ThresholdHC.SharpConstants
end

/-!
# The one-call limits for the heat central limit theorem

The cap is the integer part of one quarter of the hard budget. The tail
estimates control the higher moments on the budget scale. The mean is
handled on the finer scale of the modulus, including both floor operations.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
  (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Icc (0:ℝ) 1)

include hinf hpos hdyad hm hq in
theorem heat_call_clt_data :
    let b := fun B : ℝ => ⌊B⌋₊
    let N := fun B => b B / 4
    let P := fun B => heatCallLaw μ q (N B)
    let s := fun B => cappedMoment μ (√(N B))
    let w := fun B => modulus μ (1/√B)
    (∀ᶠ B in atTop, 0 < b B ∧ 0 < s B ∧
      Integrable (fun x => heatCallCost (N B) x ^ 2) (P B) ∧
      MemLp heatCallScore 2 (P B) ∧ Integrable (fun x => heatCallScore x ^ 4) (P B)) ∧
    Tendsto (fun B => (∫ x, heatCallCost (N B) x ∂P B) / s B) atTop
      (𝓝 (davisAlpha/davisBeta/2)) ∧
    Tendsto (fun B => variance heatCallScore (P B) / s B) atTop
      (𝓝 (davisAlpha*davisBeta/4/2)) ∧
    Tendsto (fun B => (∫ x, heatCallCost (N B) x ^ 2 ∂P B) / (b B * s B)) atTop (𝓝 0) ∧
    Tendsto (fun B => (∫ x, heatCallScore x ^ 4 ∂P B) / (b B * s B)) atTop (𝓝 0) ∧
    Tendsto (fun B => s B ^ 2 / b B) atTop (𝓝 0) ∧
    Tendsto (fun B => √(b B:ℝ) * w B / s B) atTop (𝓝 1) ∧
    Tendsto (fun B => ((∫ x, heatCallScore x ∂P B) + 1/2 - signMean μ q) / w B)
      atTop (𝓝 0) := by
  intro b N P s w
  have ht : Tendsto b atTop atTop := tendsto_nat_floor_atTop
  have hn : Tendsto N atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [ht.eventually (eventually_ge_atTop (4*k))] with i hi
    unfold N
    omega
  have hs : Tendsto s atTop atTop := (cappedMoment_diverges μ hinf).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hp (i) (hi : 0 < N i) : 0 < s i := cappedMoment_pos μ (by positivity)
  have hi : ∀ᶠ i in atTop, 0 < N i := hn.eventually (eventually_gt_atTop 0)
  have : ∀ i, IsProbabilityMeasure (P i) := fun i => heatCallLaw_probability μ q hm hq (N i)
  have moments (i) (h : 0 < N i) := heatCall_moments μ q hm hq h
  obtain ⟨cw,cz⟩ := heat_integrated μ hinf hpos hdyad
  obtain ⟨cc,zz⟩ := heat_integrated_higher μ hinf hpos hdyad
  obtain ⟨hw,hs2⟩ := budget_scales μ hpos hdyad N (by
    filter_upwards [hi] with i h
    unfold N b at *
    omega)
  change Tendsto (fun B => √(b B:ℝ) * w B / s B) atTop (𝓝 1) at hw
  have hb : Tendsto (fun i => ((∫ x, heatCallScore x ∂P i) + 1/2 - signMean μ q) / w i)
      atTop (𝓝 0) := by
    have hu := (heat_bias_limit μ hinf hpos hdyad hn (fun _ => q)
      (fun _ => hm) (fun _ => hq)).abs.const_mul 3
    rw [abs_zero, mul_zero] at hu
    have ht' : Tendsto (fun i =>
        √(b i:ℝ) * ((∫ x, heatCallScore x ∂P i) + 1/2 - signMean μ q) / s i) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [hi] with i h
      have hbn : (b i:ℝ) ≤ 9*(N i:ℝ) := by
        exact_mod_cast (show b i ≤ 9*N i by unfold N at *; omega)
      have hroot : √(b i:ℝ) ≤ 3 * √(N i) := by
        apply Real.sqrt_le_iff.mpr
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact ⟨by positivity, by norm_num; exact hbn⟩
      simp only [Function.comp_apply, P, s, (moments i h).2.2.2.2.2.1, abs_div, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [← mul_div_assoc, ← mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hroot (abs_nonneg _)) (abs_nonneg _)
    have hlim := ht'.div hw one_ne_zero
    rw [zero_div] at hlim
    refine hlim.congr' ?_
    filter_upwards [hi, ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop (0:ℝ)]
      with i h hbi hi'
    have hsp := hp i h
    have hwp : 0 < w i := budget_modulus_pos μ hi'
    rw [Pi.div_apply]
    field_simp
  have hm' : Tendsto (fun i => ∫ x, heatCallScore x ∂P i) atTop (𝓝 (signMean μ q - 1/2)) := by
    have hlim := (hb.mul (budget_modulus_zero μ)).add_const (signMean μ q - 1/2)
    rw [zero_mul, zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with i hi'
    rw [div_mul_cancel₀ _ (show w i ≠ 0 from (budget_modulus_pos μ hi').ne')]
    ring
  have hv : Tendsto (fun i => variance heatCallScore (P i) / s i) atTop
      (𝓝 (davisAlpha*davisBeta/4/2)) := by
    have hh := (cz.comp hn).sub ((hm'.pow 2).div_atTop hs)
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hi] with i h
    rw [variance_eq_sub (moments i h).2.1, sub_div]
    simp only [Function.comp_apply, s, P, Pi.pow_apply, (moments i h).2.2.2.2.2.2.1]
  have lift0 (G : ℝ → ℝ) (hg : ∀ i, 0 ≤ G i)
      (hl : Tendsto (fun i => G i / ((N i:ℝ) * s i)) atTop (𝓝 0)) :
      Tendsto (fun i => G i / ((b i:ℝ) * s i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [hi] with i h
      exact div_nonneg (hg i) (mul_nonneg (by positivity) (hp i h).le)
    · filter_upwards [hi] with i h
      refine div_le_div_of_nonneg_left (hg i) (mul_pos (by positivity) (hp i h)) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self (b i) 4) (hp i h).le
  refine ⟨?_, ?_, hv, ?_, ?_, hs2, hw, hb⟩
  · filter_upwards [hi, ht.eventually (eventually_gt_atTop 0)] with i h hbi
    exact ⟨hbi, hp i h, heatCallLaw_integrable μ q (N i) _, (moments i h).2.1, (moments i h).2.2.1⟩
  · refine (cw.comp hn).congr' ?_
    filter_upwards [hi] with i h
    simp only [Function.comp_apply, P, s, (moments i h).2.2.2.1]
  · apply lift0 _ (fun i => integral_nonneg (fun x => sq_nonneg _))
    refine (cc.comp hn).congr' ?_
    filter_upwards [hi] with i h
    simp only [Function.comp_apply, P, s, (moments i h).2.2.2.2.1]
  · apply lift0 _ (fun i => integral_nonneg (fun x => by positivity))
    refine (zz.comp hn).congr' ?_
    filter_upwards [hi] with i h
    simp only [Function.comp_apply, P, s, (moments i h).2.2.2.2.2.2.2]

end ThresholdHC.SharpConstants
end

/-!
# Critical limit law for the heat estimator

The sign kernel is fixed and its target is in the interior of the unit
interval. The Gaussian limit has variance α²/16. The same constant is
the limit of the normalized mean squared error.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter ProbabilityTheory Finset
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
  (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Icc (0:ℝ) 1)
  (hθ : signMean μ q ∈ Ioo (0:ℝ) 1)

include hinf hpos hdyad hm hq hθ

theorem heat_clt :
    let b := fun B : ℝ => ⌊B⌋₊
    let N := fun B => b B / 4
    let P := fun B => heatCallLaw μ q (N B)
    let _ : ∀ B, IsProbabilityMeasure (P B) := fun B => heatCallLaw_probability μ q hm hq (N B)
    let K := fun B => completedCount (heatCallCost (N B)) (b B)
    let avg := fun B ω => (∑ j ∈ range (K B ω), heatCallScore (ω j)) / (K B ω : ℝ)
    TendstoInDistribution (fun B ω => (max 0 (min 1 (avg B ω + 1/2)) - signMean μ q) /
      modulus μ (1/√B)) atTop id (fun B => Measure.infinitePi (fun _ : ℕ => P B))
        (gaussianReal 0 ((davisAlpha/4)^2).toNNReal) := by
  intro b N P hp K avg
  let s := fun B => cappedMoment μ (√(N B))
  obtain ⟨hg,hc,hv,hC2,hZ4,hs,hw,hbias⟩ := heat_call_clt_data μ hinf hpos hdyad q hm hq
  have ha := davisAlpha_pos
  have hd := davisBeta_pos
  have he : (davisAlpha/4)^2 = davisAlpha*davisBeta/4/2 * (davisAlpha/davisBeta/2) := by
    field_simp
    ring
  rw [he]
  exact budget_triangular_clt (a := davisAlpha/davisBeta/2) (d := davisAlpha*davisBeta/4/2)
    P b s (fun B => heatCallCost (N B)) (fun _ => heatCallScore)
    (fun _ _ => le_max_left _ _) (fun _ => measurable_heatCallCost _)
    (fun _ => measurable_heatCallScore) hg (by positivity) (by positivity)
    hc hv hC2 hZ4 hs hθ (fun B => modulus μ (1/√B)) hw hbias

theorem heat_clt_moment :
    Tendsto (fun B => heatRiskSq μ q B / modulus μ (1/√B)^2) atTop
      (𝓝 ((davisAlpha/4)^2)) := by
  let b := fun B : ℝ => ⌊B⌋₊
  let N := fun B => b B / 4
  let P := fun B => heatCallLaw μ q (N B)
  let : ∀ B, IsProbabilityMeasure (P B) := fun B => heatCallLaw_probability μ q hm hq (N B)
  let K := fun B => completedCount (heatCallCost (N B)) (b B)
  let avg := fun B ω => (∑ j ∈ range (K B ω), heatCallScore (ω j)) / (K B ω : ℝ)
  refine clipped_moments (P := fun B => Measure.infinitePi (fun _ : ℕ => P B))
    (X := avg) (r := fun B => modulus μ (1/√B)) (θ := signMean μ q) (sq_nonneg _)
    (heat_clt μ hinf hpos hdyad q hm hq hθ) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    exact budget_modulus_pos μ hB
  · intro L hL
    filter_upwards [heat_risk_upper μ hinf hpos hdyad hL] with B h
    exact h q hm hq

end ThresholdHC.SharpConstants
end

/-!
# Interior-target limit law and second moment for the balance estimator

The cap and the number of completed calls both use the integer budget.
The normalizing modulus uses the original real budget.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
  (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Icc (0:ℝ) 1)
  (hθ : signMean μ q ∈ Ioo (0:ℝ) 1)

include hinf hpos hdyad hm hq hθ

theorem balance_clt :
    let b := fun B : ℝ => ⌊B⌋₊
    let N := fun B => (b B + 10) / 15
    let P := fun B => balCallLaw μ q (N B)
    let K := fun B => completedCount (heatCallCost (N B)) (b B)
    let avg := fun B ω => (∑ j ∈ Finset.range (K B ω), heatCallScore (ω j)) / (K B ω : ℝ)
    letI : ∀ B, IsProbabilityMeasure (P B) := fun _ => balCallLaw_probability μ q hm hq _
    TendstoInDistribution
      (fun B ω => (max 0 (min 1 (avg B ω + 1/2)) - signMean μ q) / modulus μ (1/√B))
      atTop id (fun B => Measure.infinitePi (fun _ : ℕ => P B))
      (gaussianReal 0 ((3:ℝ)/16).toNNReal) := by
  intro b N P K avg
  have : ∀ B, IsProbabilityMeasure (P B) := fun _ => balCallLaw_probability μ q hm hq _
  let s := fun B => cappedMoment μ (√(N B))
  let w := fun B => modulus μ (1/√B)
  obtain ⟨hc,hv,hC,hZ,hbias⟩ := balance_call_limits μ hinf hpos hdyad
    (B := fun B : ℝ => B) tendsto_id (fun _ => q) (fun _ => hm) (fun _ => hq)
  obtain ⟨hw,hs⟩ := budget_scales μ hpos hdyad N balance_cap_fraction
  have he : Tendsto (fun B => ((∫ x, heatCallScore x ∂P B) + 1/2 - signMean μ q) / w B)
      atTop (𝓝 0) := clipped_bias (b := b) (s := s) hw hbias
  have hg : ∀ᶠ B in atTop, 0 < b B ∧ 0 < s B ∧
      Integrable (fun x => heatCallCost (N B) x ^ 2) (P B) ∧
      MemLp heatCallScore 2 (P B) ∧ Integrable (fun x => heatCallScore x ^ 4) (P B) := by
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (51:ℕ))] with B hB
    have hn : 0 < N B := by unfold N b; omega
    have hx := balCall_moments μ q hm hq hn
    exact ⟨by unfold b; omega, cappedMoment_pos μ (by positivity),
      balCallLaw_integrable μ q (N B) _, hx.2.1,hx.2.2.1⟩
  have h := budget_triangular_clt P b s (fun B => heatCallCost (N B)) (fun _ => heatCallScore)
    (fun _ _ => le_max_left _ _) (fun _ => measurable_heatCallCost _)
    (fun _ => measurable_heatCallScore) hg one_pos (by norm_num : (0:ℝ) ≤ 3/16)
    hc hv hC hZ hs hθ w hw he
  rw [mul_one] at h
  exact h

theorem balance_clt_moment :
    Tendsto (fun B => balanceRiskSq μ q B / modulus μ (1/√B)^2) atTop (𝓝 (3/16)) := by
  let N := fun B : ℝ => (⌊B⌋₊ + 10) / 15
  let P := fun B => balCallLaw μ q (N B)
  have : ∀ B, IsProbabilityMeasure (P B) := fun _ => balCallLaw_probability μ q hm hq _
  have h := balance_clt μ hinf hpos hdyad q hm hq hθ
  refine clipped_moments (by norm_num : (0:ℝ) ≤ 3/16) h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    exact budget_modulus_pos μ hB
  · intro L hL
    filter_upwards [balance_risk_upper μ hinf hpos hdyad hL] with B hB
    exact hB q hm hq

end ThresholdHC.SharpConstants
end
