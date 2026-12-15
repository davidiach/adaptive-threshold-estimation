import ThresholdHC.Tier6.HardPairModel

/-!
# Scaling the clipped modulus

All probabilities are for the original gap law, not for the drift 2D.
The argument uses a single dyadic ratio and allows atoms.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ThresholdHC.SharpConstants
open ThresholdHC.Tier6

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Distribution function of the gap. -/
def gapCDF (x : ℝ) : ℝ := μ.real {d | d.val ≤ x}

/-- Capped inverse moment. This equals twice the paper's A(2/t). -/
def cappedMoment (t : ℝ) : ℝ := ∫ d, min t (1 / d.val) ∂μ

lemma cappedMoment_integrable {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun d : Gap => min t (1 / d.val)) μ := by
  refine (integrable_const t).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun d => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht (one_div_nonneg.mpr d.property.1.le))]
  exact min_le_left _ _

omit [IsProbabilityMeasure μ] in
theorem cappedMoment_modulus {t : ℝ} (ht : 0 < t) :
    cappedMoment μ t = t * modulus μ (1 / t) := by
  rw [cappedMoment, modulus, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  simp only [clippedGap, mul_min_of_nonneg _ _ ht.le, mul_one, ← mul_div_assoc]
  rw [div_self ht.ne']

theorem cappedMoment_layer {t : ℝ} (ht : 0 ≤ t) :
    cappedMoment μ t = ∫ s in (0 : ℝ)..t, gapCDF μ (1 / s) := by
  rw [intervalIntegral.integral_of_le ht, cappedMoment,
    (cappedMoment_integrable μ ht).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun d => le_min ht (one_div_nonneg.mpr d.property.1.le))
      (M := t) (Eventually.of_forall fun d => min_le_left _ _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  unfold gapCDF
  congr 1
  ext d
  simp only [mem_ofPred_eq, le_min_iff, hs.2, true_and, le_div_iff₀ d.property.1,
    le_div_iff₀ hs.1, mul_comm s]


lemma gapCDF_mono : Monotone (gapCDF μ) :=
  fun _ _ hab => measureReal_mono (fun _ hx => le_trans hx hab)

omit [IsProbabilityMeasure μ] in
lemma gapCDF_nonneg (x : ℝ) : 0 ≤ gapCDF μ x := measureReal_nonneg

omit [IsProbabilityMeasure μ] in
lemma cappedMoment_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cappedMoment μ t :=
  integral_nonneg fun d => le_min ht (one_div_nonneg.mpr d.property.1.le)

lemma cappedMoment_pos {t : ℝ} (ht : 0 < t) : 0 < cappedMoment μ t := by
  have hh : 0 < min t 1 := lt_min ht one_pos
  have h : (∫ _ : Gap, min t 1 ∂μ) ≤ cappedMoment μ t := by
    refine integral_mono (integrable_const _) (cappedMoment_integrable μ ht.le) ?_
    intro d
    exact min_le_min le_rfl ((le_div_iff₀ d.property.1).2 (by linarith [d.property.2]))
  simpa using lt_of_lt_of_le (show 0 < (∫ _ : Gap, min t 1 ∂μ) by simpa) h

lemma cappedMoment_incr {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (t - s) * gapCDF μ (1 / t) ≤ cappedMoment μ t - cappedMoment μ s ∧
    cappedMoment μ t - cappedMoment μ s ≤ (t - s) * gapCDF μ (1 / s) := by
  have ht := hs.trans_le hst
  have step (a : ℝ) :
      ∫ d, {d : Gap | d.val ≤ 1 / a}.indicator (fun _ => t - s) d ∂μ =
        (t - s) * gapCDF μ (1 / a) := by
    rw [integral_indicator (measurableSet_le measurable_subtype_coe measurable_const)]
    simp [gapCDF, mul_comm, Measure.real]
  have hi (a : ℝ) : Integrable ({d : Gap | d.val ≤ 1 / a}.indicator (fun _ => t-s)) μ :=
    (integrable_const _).indicator (measurableSet_le measurable_subtype_coe measurable_const)
  have hc := (cappedMoment_integrable μ ht.le).sub (cappedMoment_integrable μ hs.le)
  rw [← step t, ← step s, cappedMoment, cappedMoment,
    ← integral_sub (cappedMoment_integrable μ ht.le) (cappedMoment_integrable μ hs.le)]
  constructor
  · apply integral_mono (hi t) hc
    intro d
    simp only [Pi.sub_apply, indicator, mem_ofPred_eq, le_div_iff₀ ht]
    split_ifs with h
    · have h' : t ≤ 1 / d.val := (le_div_iff₀ d.property.1).2 (by rwa [mul_comm])
      rw [min_eq_left h', min_eq_left (hst.trans h')]
    · exact sub_nonneg.mpr (min_le_min hst le_rfl)
  · apply integral_mono hc (hi s)
    intro d
    simp only [Pi.sub_apply, indicator, mem_ofPred_eq, le_div_iff₀ hs]
    split_ifs with h
    · have h' : s ≤ 1 / d.val := (le_div_iff₀ d.property.1).2 (by rwa [mul_comm])
      rw [min_eq_left h']
      exact sub_le_sub (min_le_left _ _) le_rfl
    · have h' : 1 / d.val ≤ s := (div_le_iff₀ d.property.1).2 (by rw [mul_comm]; exact (not_le.mp h).le)
      rw [min_eq_right h', min_eq_right (h'.trans hst), sub_self]


section Dyadic

variable (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hpos hdyad

/-- Each additional band eventually contributes a quarter of the last scale.
There is no uniformity requirement on the threshold in k. -/
theorem cappedMoment_bands (k : ℕ) :
    ∀ᶠ t : ℝ in atTop, (k : ℝ) / 4 * (t * gapCDF μ (1 / t)) ≤ cappedMoment μ t := by
  induction k with
  | zero =>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simpa using cappedMoment_nonneg μ ht.le
  | succ k ih =>
    have hlim : Tendsto (fun t => (k : ℝ) * (gapCDF μ (2 * t⁻¹) / gapCDF μ t⁻¹))
        atTop (𝓝 ((k : ℝ) * 2)) :=
      (hdyad.comp tendsto_inv_atTop_nhdsGT_zero).const_mul _
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (tendsto_id.atTop_div_const (show (0:ℝ) < 2 by norm_num)).eventually ih,
      hlim.eventually (Ioi_mem_nhds (show (k : ℝ) * 2 - 2 < k * 2 by linarith))] with t ht ih' hh
    change (k : ℝ) / 4 * (t / 2 * gapCDF μ (1 / (t / 2))) ≤ cappedMoment μ (t / 2) at ih'
    have hinc := (cappedMoment_incr μ (half_pos ht) (half_le_self ht.le)).1
    have e : 1 / (t / 2) = 2 * (1 / t) := by ring
    rw [e] at ih'
    change (k : ℝ) * 2 - 2 < (k : ℝ) * (gapCDF μ (2 * t⁻¹) / gapCDF μ t⁻¹) at hh
    rw [← mul_div_assoc, lt_div_iff₀ (hpos _ (inv_pos.mpr ht)), ← one_div t] at hh
    push_cast
    linarith only [ih', hinc, mul_lt_mul_of_pos_left hh ht]

theorem cappedMoment_negligible :
    Tendsto (fun t => t * gapCDF μ (1 / t) / cappedMoment μ t) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans (div_pos (mul_pos ht (hpos _ (by positivity))) (cappedMoment_pos μ ht))
  · obtain ⟨k, hk⟩ := exists_nat_gt (4 / b)
    filter_upwards [cappedMoment_bands μ hpos hdyad k, eventually_gt_atTop (0:ℝ)] with t h ht
    rw [div_lt_iff₀ (cappedMoment_pos μ ht)]
    have he := mul_lt_mul_of_pos_right ((div_lt_iff₀ hb).mp hk)
      (mul_pos ht (hpos (1 / t) (by positivity)))
    linarith only [he, mul_le_mul_of_nonneg_left h hb.le]

private theorem cappedMoment_scale_ge {c : ℝ} (hc : 1 ≤ c) :
    Tendsto (fun t => cappedMoment μ (c * t) / cappedMoment μ t) atTop (𝓝 1) := by
  have lim : Tendsto (fun t => 1 + (c - 1) * (t * gapCDF μ (1 / t) / cappedMoment μ t))
      atTop (𝓝 1) := by
    simpa using ((cappedMoment_negligible μ hpos hdyad).const_mul (c-1)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := le_mul_of_one_le_left ht.le hc
    exact (one_le_div (cappedMoment_pos μ ht)).2
      (sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h) (gapCDF_nonneg μ _)).trans
        (cappedMoment_incr μ ht h).1))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := (cappedMoment_incr μ ht (le_mul_of_one_le_left ht.le hc)).2
    rw [div_le_iff₀ (cappedMoment_pos μ ht), add_mul, mul_assoc,
      div_mul_cancel₀ _ (cappedMoment_pos μ ht).ne']
    linarith only [h]

theorem cappedMoment_slow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => cappedMoment μ (c * t) / cappedMoment μ t) atTop (𝓝 1) := by
  rcases le_total 1 c with h|h
  · exact cappedMoment_scale_ge μ hpos hdyad h
  have hh := (cappedMoment_scale_ge μ hpos hdyad ((one_le_inv₀ hc).2 h)).comp
    (tendsto_id.const_mul_atTop hc)
  simpa [Function.comp_def, inv_mul_cancel_left₀ hc.ne'] using hh.inv₀ (by norm_num)


/-- The budget rescaling used for the equal-risk comparison in Section 7. -/
theorem modulus_budget_ratio {r : ℝ} (hr : 0 < r) :
    Tendsto (fun B => modulus μ (1 / √(r * B)) / modulus μ (1 / √B))
      atTop (𝓝 (1 / √r)) := by
  have hh := ((cappedMoment_slow μ hpos hdyad (Real.sqrt_pos.mpr hr)).comp
    Real.tendsto_sqrt_atTop).div_const (√r)
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  simp only [Function.comp_apply, Real.sqrt_mul hr.le,
    cappedMoment_modulus μ (Real.sqrt_pos.mpr hB),
    cappedMoment_modulus μ (mul_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hB))]
  rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hr).ne',
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hB).ne']

/-- The risk limits are hypotheses. No estimator is defined by this corollary. -/
theorem equal_error_of_limits (heat balance : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : Tendsto (fun B => heat B / modulus μ (1 / √B)) atTop (𝓝 a))
    (hbal : Tendsto (fun B => balance B / modulus μ (1 / √B)) atTop (𝓝 b)) :
    Tendsto (fun B => heat ((a / b)^2 * B) / balance B) atTop (𝓝 1) := by
  have hr : 0 < (a/b)^2 := by positivity
  have h := ((hh.comp (tendsto_id.const_mul_atTop hr)).mul
    (modulus_budget_ratio μ hpos hdyad hr)).div hbal hb.ne'
  rw [Real.sqrt_sq (by positivity : 0 ≤ a/b),
    show a * (1 / (a / b)) / b = 1 by field_simp] at h
  have hp (t : ℝ) (ht : 0 < t) : 0 < modulus μ (1 / √t) := by
    have hh' := cappedMoment_pos μ (Real.sqrt_pos.mpr ht)
    rw [cappedMoment_modulus μ (Real.sqrt_pos.mpr ht)] at hh'
    exact pos_of_mul_pos_right hh' (Real.sqrt_nonneg _)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  simp only [Function.comp_apply, id_eq, Pi.div_apply]
  rw [div_mul_div_cancel₀ (hp _ (mul_pos hr hB)).ne', div_div_div_cancel_right₀ (hp B hB).ne']

end Dyadic


/-- The nonintegrable case of monotone convergence, without assuming a density. -/
theorem cappedMoment_diverges
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ) :
    Tendsto (cappedMoment μ) atTop atTop := by
  let f (n : ℕ) (d : Gap) := ENNReal.ofReal (min (n : ℝ) (1 / d.val))
  have hm : Monotone f := fun _ _ h _ => ENNReal.ofReal_le_ofReal (min_le_min (by exact_mod_cast h) le_rfl)
  have he : (⨆ n, ∫⁻ d, f n d ∂μ) = ⊤ := by
    rw [← lintegral_iSup (fun n => by unfold f; fun_prop) hm]
    by_contra hn
    apply hinf
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    refine lt_of_le_of_lt (lintegral_mono ?_) (lt_top_iff_ne_top.mpr hn)
    intro d
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / d.val)
    refine le_iSup_of_le n ?_
    change ‖1 / d.val‖ₑ ≤ f n d
    rw [Real.enorm_eq_ofReal (one_div_nonneg.mpr d.property.1.le)]
    simp only [f, min_eq_right hn'.le, le_refl]
  refine tendsto_atTop.2 fun a => ?_
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp
    (show ENNReal.ofReal a < ⨆ n, ∫⁻ d, f n d ∂μ by rw [he]; exact ENNReal.ofReal_lt_top)
  have han : a < cappedMoment μ n := by
    unfold f at hn
    rw [← ofReal_integral_eq_lintegral_ofReal (cappedMoment_integrable μ
      (show 0 ≤ (n:ℝ) by positivity)) (Eventually.of_forall fun d =>
        le_min (by positivity) (one_div_nonneg.mpr d.property.1.le))] at hn
    exact lt_of_not_ge fun h => (not_le.mpr hn) (ENNReal.ofReal_le_ofReal h)
  filter_upwards [eventually_ge_atTop (n:ℝ)] with t ht
  exact han.le.trans (integral_mono (cappedMoment_integrable μ (by positivity))
    (cappedMoment_integrable μ ((Nat.cast_nonneg n).trans ht)) fun d => min_le_min ht le_rfl)

omit [IsProbabilityMeasure μ] in
/-- At finite inverse moment, the capped moment converges to the ordinary one. -/
theorem cappedMoment_converges (h : Integrable (fun d : Gap => 1 / d.val) μ) :
    Tendsto (cappedMoment μ) atTop (𝓝 (∫ d, 1 / d.val ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun d : Gap => 1 / d.val)
    (F := fun t d => min t (1 / d.val)) ?_ ?_ h ?_
  · exact Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine Eventually.of_forall fun d => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min ht (one_div_nonneg.mpr d.property.1.le))]
    exact min_le_right _ _
  · refine Eventually.of_forall fun d => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 / d.val)] with t ht
    exact (min_eq_right ht).symm

private lemma layer_integrable {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s => gapCDF μ (1 / s)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (C := (1:ℝ)) (by simp : volume (Ioc a b) ≠ ⊤)).mono'
    (((gapCDF_mono μ).measurable.comp (by fun_prop : Measurable (fun s : ℝ => 1/s))).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gapCDF_nonneg μ _)]
  exact (measureReal_mono (subset_univ _)).trans (by simp)

theorem cappedMoment_diff {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    cappedMoment μ t - cappedMoment μ s = ∫ y in s..t, gapCDF μ (1 / y) := by
  rw [cappedMoment_layer μ (hs.trans hst), cappedMoment_layer μ hs,
    ← intervalIntegral.integral_add_adjacent_intervals
      (layer_integrable μ hs) (layer_integrable μ hst), add_sub_cancel_left]

private lemma cdf_log_bounds {a b T t : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (h : ∀ s ≥ T, a ≤ gapCDF μ (1 / s) * s ∧ gapCDF μ (1 / s) * s ≤ b) :
    a * (Real.log t - Real.log T) ≤ cappedMoment μ t - cappedMoment μ T ∧
    cappedMoment μ t - cappedMoment μ T ≤ b * (Real.log t - Real.log T) := by
  have hp (s : ℝ) (hs : s ∈ uIcc T t) : 0 < s := by
    rw [uIcc_of_le ht] at hs
    exact hT.trans_le hs.1
  have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume T t :=
    (continuousOn_id.inv₀ (fun s hs => (hp s hs).ne')).intervalIntegrable
  have he : (∫ s : ℝ in T..t, s⁻¹) = Real.log t - Real.log T := by
    rw [integral_inv (fun hz => (lt_irrefl _) (hp 0 hz)),
      Real.log_div (hT.trans_le ht).ne' hT.ne']
  rw [cappedMoment_diff μ hT.le ht, ← he, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on ht (hi.const_mul _) (layer_integrable μ ht)
    intro s hs
    rw [← div_eq_mul_inv, div_le_iff₀ (hT.trans_le hs.1)]
    exact (h s hs.1).1
  · apply intervalIntegral.integral_mono_on ht (layer_integrable μ ht) (hi.const_mul _)
    intro s hs
    rw [← div_eq_mul_inv, le_div_iff₀ (hT.trans_le hs.1)]
    exact (h s hs.1).2


/-- Exact first-order law for any distribution with a linear lower tail. -/
theorem cappedMoment_log {c : ℝ}
    (h : Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => cappedMoment μ t / Real.log t) atTop (𝓝 c) := by
  have hh : Tendsto (fun s => gapCDF μ (1 / s) * s) atTop (𝓝 c) := by
    simpa [Function.comp_def, one_div, div_eq_mul_inv] using h.comp tendsto_inv_atTop_nhdsGT_zero
  have aux (a b : ℝ) (ha : a < c) (hb : c < b) :
      ∃ L U : ℝ, ∀ᶠ t : ℝ in atTop,
        a + L / Real.log t ≤ cappedMoment μ t / Real.log t ∧
        cappedMoment μ t / Real.log t ≤ b + U / Real.log t := by
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((eventually_gt_atTop (0:ℝ)).and (hh.eventually (Icc_mem_nhds ha hb)))
    refine ⟨cappedMoment μ T - a * Real.log T, cappedMoment μ T - b * Real.log T, ?_⟩
    filter_upwards [eventually_ge_atTop T, eventually_gt_atTop (1:ℝ)] with t ht ht'
    obtain ⟨h₁,h₂⟩ := cdf_log_bounds μ (hT T le_rfl).1 ht
      (fun s hs => (hT s hs).2)
    have hlog := Real.log_pos ht'
    constructor
    · rw [le_div_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
      linarith
    · rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
      linarith
  have lim (a L : ℝ) : Tendsto (fun t => a + L / Real.log t) atTop (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := L)).div_atTop Real.tendsto_log_atTop).const_add a
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨m,ham,hmc⟩ := exists_between ha
    obtain ⟨L, U, hu⟩ := aux m (c+1) hmc (by linarith)
    filter_upwards [hu, (lim m L).eventually (Ioi_mem_nhds ham)] with t ht ht'
    exact lt_of_lt_of_le ht' ht.1
  · obtain ⟨m,hcm,hmb⟩ := exists_between hb
    obtain ⟨L, U, hu⟩ := aux (c-1) m (by linarith) hcm
    filter_upwards [hu, (lim m U).eventually (Iio_mem_nhds hmb)] with t ht ht'
    exact lt_of_le_of_lt ht.2 ht'

theorem modulus_linear_tail {c : ℝ}
    (h : Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun B => √B * modulus μ (1 / √B) / Real.log B) atTop (𝓝 (c / 2)) := by
  refine (((cappedMoment_log μ h).comp Real.tendsto_sqrt_atTop).div_const 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
  simp only [Function.comp_apply, cappedMoment_modulus μ (Real.sqrt_pos.mpr hB),
    Real.log_sqrt hB.le]
  ring

/-- Exact closed form for the uniform gap law, specified by its CDF. -/
theorem modulus_uniform (hu : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → gapCDF μ x = 2 * x)
    {B : ℝ} (hB : 4 ≤ B) :
    modulus μ (1 / √B) = (2 + Real.log (B / 4)) / √B := by
  have ht : 2 ≤ √B := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have he : cappedMoment μ 2 = 2 := by
    have hc (d : Gap) : min 2 (1 / d.val) = 2 :=
      min_eq_left ((le_div_iff₀ d.property.1).2 (by linarith [d.property.2]))
    simp only [cappedMoment, hc]
    simp
  have h (s : ℝ) (hs : 2 ≤ s) : gapCDF μ (1 / s) * s = 2 := by
    have hp : 0 < s := by linarith
    rw [hu _ (by positivity) (one_div_le_one_div_of_le (by norm_num) hs)]
    field_simp
  have hh := cdf_log_bounds μ (by norm_num : (0 : ℝ) < 2) ht
    (a := 2) (b := 2) (fun s hs => ⟨(h s hs).ge, (h s hs).le⟩)
  have hp : 0 < √B := by linarith
  rw [cappedMoment_modulus μ hp, he, Real.log_sqrt (by linarith)] at hh
  rw [eq_div_iff hp.ne', Real.log_div (by linarith) (by norm_num),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast
  linarith

end ThresholdHC.SharpConstants
end
