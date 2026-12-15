import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.HeatMoments

/-!
# Integrating a capped single-coin profile

For x = 2D and t tending to infinity, only the band M/t ≤ x ≤ τ
matters to first order. This applies to costs and second moments.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinf hpos hdyad in
theorem moving_band {M τ : ℝ} (hM : 0 < M) (hτ : 0 < τ) :
    Tendsto (fun t => (∫ d, bandDirection (M/t) τ d ∂μ) / cappedMoment μ t) atTop (𝓝 (1/2)) := by
  have hc : 0 < 2/M := by positivity
  have h := ((bandDirection_limit μ hinf hpos hdyad hτ).comp
    (tendsto_id.const_mul_atTop hc)).mul (cappedMoment_slow μ hpos hdyad hc)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply, id_eq, div_mul_div_cancel₀
    (cappedMoment_pos μ (mul_pos hc ht)).ne', show 2 / (2/M*t) = M/t by field_simp]

private theorem moving_band_compare {M τ ε K t a : ℝ} (hM : 2 ≤ M) (ht : 0 < t)
    (F : Gap → ℝ) (hm : Measurable F)
    (hb : ∀ d : Gap, 0 ≤ F d ∧ F d ≤ K * min t (1 / (2*d.val)))
    (ha : ∀ d : Gap, M ≤ 2*d.val*t → 2*d.val ≤ τ → |2*d.val * F d - a| ≤ ε) :
    let b := ∫ d, bandDirection (M/t) τ d ∂μ
    let r := ∫ d, F d ∂μ
    (a-ε)*b ≤ r ∧ r ≤ (a+ε)*b + K * (cappedMoment μ t - 2*b) := by
  let g (d : Gap) := min t (1/d.val)
  let h := bandDirection (M/t) τ
  have hM' : 0 < M := by linarith
  have hK : 0 ≤ K := by
    let d : Gap := ⟨1/2, by norm_num⟩
    exact nonneg_of_mul_nonneg_left ((hb d).1.trans (hb d).2) (lt_min ht
      (one_div_pos.mpr (mul_pos (by norm_num) d.property.1)))
  have hi : Integrable h μ := (integrable_const (1/(M/t))).mono'
    (bandDirection_measurable _ _).aestronglyMeasurable
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs]
      exact bandDirection_bound (by positivity) _ d)
  have hg : Integrable g μ := cappedMoment_integrable μ ht.le
  have hF : Integrable F μ := (integrable_const (K*t)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb d).1]
      exact (hb d).2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK))
  have he (d : Gap) : (a-ε)*h d ≤ F d ∧ F d ≤ (a+ε)*h d + K*(g d-2*h d) := by
    have hd := d.property.1
    unfold h g bandDirection
    split_ifs with hc
    · have h' := (div_le_iff₀ ht).1 hc.1
      have hcap : 1/d.val ≤ t := (div_le_iff₀ hd).2 (by nlinarith)
      rw [min_eq_right hcap, show 1 / d.val - 2 * (1 / (2 * d.val)) = 0 by ring,
        mul_zero, add_zero, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
        div_le_iff₀ (by positivity : 0 < 2*d.val), le_div_iff₀ (by positivity : 0 < 2*d.val)]
      have hh := abs_le.mp (ha d h' hc.2)
      constructor <;> linarith
    · simp only [mul_zero, zero_add, sub_zero]
      exact ⟨(hb d).1, (hb d).2.trans (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (one_div_le_one_div_of_le hd (by linarith))) hK)⟩
  have hi' : Integrable (fun d => g d - 2*h d) μ := hg.sub (hi.const_mul 2)
  have hlo := integral_mono (hi.const_mul (a-ε)) hF (fun d => (he d).1)
  have hhi := integral_mono hF ((hi.const_mul (a+ε)).add (hi'.const_mul K)) (fun d => (he d).2)
  simp only [Pi.add_apply] at hlo hhi
  rw [integral_const_mul] at hlo
  rw [integral_add (hi.const_mul _) (hi'.const_mul _), integral_const_mul,
    integral_const_mul, integral_sub hg (hi.const_mul _), integral_const_mul] at hhi
  exact ⟨hlo,hhi⟩

include hinf hpos hdyad in
theorem integrate_profile {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    {a K : ℝ} (F : ι → Gap → ℝ) (hm : ∀ i, Measurable (F i))
    (hb : ∀ i (d : Gap), 0 ≤ F i d ∧ F i d ≤ K * min (t i) (1 / (2*d.val)))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ M τ : ℝ, 2 ≤ M ∧ 0 < τ ∧
      ∀ i (d : Gap), M ≤ 2*d.val*t i → 2*d.val ≤ τ → |2*d.val * F i d - a| ≤ ε) :
    Tendsto (fun i => (∫ d, F i d ∂μ) / cappedMoment μ (t i)) l (𝓝 (a/2)) := by
  have aux (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l,
      a/2 - ε < (∫ d, F i d ∂μ) / cappedMoment μ (t i) ∧
      (∫ d, F i d ∂μ) / cappedMoment μ (t i) < a/2 + ε := by
    obtain ⟨M,τ,hM,hτ,h⟩ := ha ε hε
    have hlim := (moving_band μ hinf hpos hdyad (M := M) (by linarith) hτ).comp ht
    have h₁ := (hlim.const_mul (a-ε)).eventually
      (Ioi_mem_nhds (show a/2-ε < (a-ε)*(1/2) by linarith))
    have h₂ := ((hlim.const_mul (a+ε)).add (((hlim.const_mul 2).const_sub 1).const_mul K)).eventually
      (Iio_mem_nhds (show (a+ε)*(1/2) + K*(1-2*(1/2)) < a/2+ε by linarith))
    filter_upwards [h₁,h₂,ht.eventually (eventually_gt_atTop (0:ℝ))] with i hl hu hi
    have hp := cappedMoment_pos μ hi
    obtain ⟨lo,up⟩ := moving_band_compare μ hM hi (F i) (hm i) (hb i) (h i)
    have hlow := div_le_div_of_nonneg_right lo hp.le
    have hupp := div_le_div_of_nonneg_right up hp.le
    rw [mul_div_assoc] at hlow
    rw [add_div, mul_div_assoc, mul_div_assoc, sub_div, div_self hp.ne', mul_div_assoc] at hupp
    exact ⟨lt_of_lt_of_le hl hlow, lt_of_le_of_lt hupp hu⟩
  refine tendsto_order.2 ⟨fun b hb' => ?_, fun b hb' => ?_⟩
  · filter_upwards [aux (a/2-b) (by linarith)] with i hi
    linarith [hi.1]
  · filter_upwards [aux (b-a/2) (by linarith)] with i hi
    linarith [hi.2]

end ThresholdHC.SharpConstants
end

/-!
Transferring exponential truncation error and logarithmic drift error
through the critical margin integral. This uses a dyadic ratio only.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

private theorem small_log_error {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : ℝ, 0 < x → x ≤ τ → x * (K * log (2/x)) ≤ ε / 2 := by
  refine ⟨ε^2/(32*K^2), by positivity, fun x hx hx' => ?_⟩
  have hh := Real.log_le_sub_one_of_pos (show 0 < √(2/x) by positivity)
  rw [Real.log_sqrt (by positivity)] at hh
  have hsq : (2 * x * K * √(2/x))^2 = 8 * x * K^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hm : 2 * x * K * √(2/x) ≤ ε/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have hv := (le_div_iff₀ (by positivity : 0 < 32*K^2)).mp hx'
    nlinarith
  linarith only [hm, mul_le_mul_of_nonneg_left (show log (2/x) ≤ 2 * √(2/x) by linarith)
    (mul_pos hx hK).le]

private theorem large_exp_error {ε K : ℝ} (hε : 0 < ε) (_hK : 0 < K) :
    ∃ M : ℝ, 2 ≤ M ∧ K * exp (-(M^2)/16) ≤ ε / 2 := by
  obtain ⟨M,hM⟩ := exists_gt (max 2 (16*K/ε))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hM
  refine ⟨M, ha.le, ?_⟩
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have he := Real.add_one_le_exp (M^2/16)
  have he' : 2*(16*K/ε) ≤ M^2 := by nlinarith
  have h := (div_lt_iff₀ hε).mp hb
  nlinarith [mul_le_mul_of_nonneg_right he hε.le,
    mul_le_mul_of_nonneg_right he' hε.le, div_mul_cancel₀ (16*K) hε.ne']

theorem integrate_capped_profile (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    (F : ℝ → ℕ → ℝ) (G : ℝ → ℝ) (a : ℝ) (hm : ∀ n : ℕ, Continuous (fun x => F x n))
    {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hb : ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ n, 0 ≤ F x n ∧ F x n ≤ K * min (√(n:ℝ)) (1 / x))
    (hc : ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ n : ℕ, ∀ M : ℝ, 0 ≤ M → M ≤ x * √n →
      |F x n - G x| ≤ K * exp (-(M^2)/16) / x)
    (hg : ∀ x : ℝ, 0 < x → x ≤ 1 → |G x - a/x| ≤ L * log (2/x)) :
    Tendsto (fun n : ℕ => (∫ d : Gap, F (2*d.val) n ∂μ) / cappedMoment μ (√n))
      atTop (𝓝 (a/2)) := by
  have hx (d : Gap) : 0 < 2*d.val ∧ 2*d.val ≤ 1 := by
    constructor <;> linarith [d.property.1,d.property.2]
  refine integrate_profile μ hinf hpos hdyad (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop) (K := K) (fun n d => F (2*d.val) n)
    (fun n => (hm n).measurable.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val)))
    (fun n d => hb _ (hx d).1 (hx d).2 n) ?_
  intro ε hε
  obtain ⟨M,hM,h₁⟩ := large_exp_error hε hK
  obtain ⟨τ,hτ,h₂⟩ := small_log_error hε hL
  refine ⟨M,τ,hM,hτ,fun n d hnt hd => ?_⟩
  generalize he : 2*d.val = x at *
  obtain ⟨hp,hu⟩ : 0 < x ∧ x ≤ 1 := he ▸ hx d
  have ht := abs_sub_le (F x n) (G x) (a / x)
  have hh := hc x hp hu n M (by linarith) hnt
  rw [show x * F x n - a = x * (F x n - a / x) by field_simp,
    abs_mul, abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le, (le_div_iff₀ hp).mp hh,
    mul_le_mul_of_nonneg_left (hg _ hp hu) hp.le, h₁, h₂ _ hp hd]

end ThresholdHC.SharpConstants
end

/-!
# Leading integrated moments on every critical gap law

The factor of two comes from expressing the normalization in gaps, but
the coin recursion in drifts. No regularity of the sign law is needed.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

theorem heatCappedSecond_neg (x : ℝ) (N : ℕ) :
    heatCappedSecond (-x) N = heatCappedSecond x N := by
  unfold heatCappedSecond heatPaidSq
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← heatRow_reflect]
  refine heatRow_congr fun u v hn => ?_
  rw [heatStop, heatStop, heatIncoming_eq _ _ _ _ hn, heatIncoming_eq _ _ _ _ (by omega),
    heatAbs_symm v u, heatPay_reflect, neg_sq]
  simp only [heatLike, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem heat_sign_invariance (q x : ℝ) (N : ℕ) :
    q * heatCappedWork x N + (1-q) * heatCappedWork (-x) N = heatCappedWork x N ∧
    q * heatCappedSecond x N + (1-q) * heatCappedSecond (-x) N = heatCappedSecond x N := by
  rw [heatCappedWork_neg, heatCappedSecond_neg]
  constructor <;> ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinf hpos hdyad

theorem heat_integrated :
    Tendsto (fun n : ℕ => (∫ d : Gap, heatCappedWork (2*d.val) n ∂μ) /
      cappedMoment μ (√n)) atTop (𝓝 (davisAlpha / davisBeta / 2)) ∧
    Tendsto (fun n : ℕ => (∫ d : Gap, heatCappedSecond (2*d.val) n ∂μ) /
      cappedMoment μ (√n)) atTop (𝓝 (davisAlpha * davisBeta / 4 / 2)) := by
  obtain ⟨K,hK,hcap⟩ := heat_caps
  obtain ⟨L,hL,hlim⟩ := heat_moments
  constructor
  · refine integrate_capped_profile μ hinf hpos hdyad heatCappedWork heatWork _
      continuous_heatCappedWork hK hL (fun x hp hx n => (hcap x hp hx n).1)
      (fun x hp hx n M hm ht => ((hcap x hp hx n).2.2 M hm ht).1) ?_
    intro x hp hx
    rw [div_div]
    exact (hlim x hp hx).1
  · refine integrate_capped_profile μ hinf hpos hdyad heatCappedSecond heatSecond _
      continuous_heatCappedSecond hK hL (fun x hp hx n => (hcap x hp hx n).2.1)
      (fun x hp hx n M hm ht => ((hcap x hp hx n).2.2 M hm ht).2) ?_
    intro x hp hx
    rw [div_div]
    exact (hlim x hp hx).2

/-- This is a one-call work times second-moment limit. The question of
realizing a budgeted algorithm with this leading risk is separate. -/
theorem heat_integrated_product :
    Tendsto (fun n : ℕ => ((∫ d : Gap, heatCappedWork (2*d.val) n ∂μ) *
      (∫ d : Gap, heatCappedSecond (2*d.val) n ∂μ)) / (cappedMoment μ (√n))^2)
      atTop (𝓝 ((davisAlpha/4)^2)) := by
  obtain ⟨hw,hs⟩ := heat_integrated μ hinf hpos hdyad
  have h := hw.mul hs
  have hb := davisBeta_pos
  rw [show davisAlpha / davisBeta / 2 * (davisAlpha * davisBeta / 4 / 2) =
    (davisAlpha/4)^2 by field_simp; ring] at h
  simpa only [div_mul_div_comm, sq] using h

end ThresholdHC.SharpConstants
end

/-!
# Integrated higher moments of the heat rule

The cost at a fixed fraction of the cap has the same first-order asymptotic
as at the cap itself. The two-cap comparison then makes the integrated second
work moment negligible on the scale n times the capped inverse moment. The
fourth score moment is smaller still.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem heatProfile_integrable {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun d : Gap => f (2*d.val)) μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hm : Measurable (fun d : Gap => f (2*d.val)) :=
    hf.measurable.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val))
  refine (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun d => ?_)
  exact hC _ ⟨by linarith [d.property.1], by linarith [d.property.2]⟩

private theorem cappedMoment_order {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) :
    cappedMoment μ s ≤ cappedMoment μ t :=
  integral_mono (cappedMoment_integrable μ hs) (cappedMoment_integrable μ (hs.trans h))
    (fun _ => min_le_min h le_rfl)

private theorem floor_le_cap {η : ℝ} (hη : 0 < η) (hu : η ≤ 1) (n : ℕ) :
    ⌊η * n⌋₊ ≤ n := by
  have hf := (Nat.floor_le (show 0 ≤ η * (n:ℝ) by positivity)).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg n) hu)
  exact_mod_cast hf

variable (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hpos hdyad in
theorem cappedMoment_fraction {η : ℝ} (hη : 0 < η) (hu : η ≤ 1) :
    Tendsto (fun n : ℕ => cappedMoment μ (√(⌊η*n⌋₊:ℝ)) / cappedMoment μ (√n))
      atTop (𝓝 1) := by
  have hslow := (cappedMoment_slow μ hpos hdyad
    (show 0 < √(η/2) by positivity)).comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hslow tendsto_const_nhds ?_ ?_
  · have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hη
    filter_upwards [hh.eventually (eventually_ge_atTop (2:ℝ))] with n hn
    simp only [Function.comp_apply] at hn ⊢
    apply div_le_div_of_nonneg_right _ (cappedMoment_nonneg μ (sqrt_nonneg _))
    apply cappedMoment_order μ (by positivity)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith only [hn, Nat.lt_floor_add_one (η*(n:ℝ))])
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [div_le_iff₀ (cappedMoment_pos μ (by positivity)), one_mul]
    exact cappedMoment_order μ (sqrt_nonneg _) (Real.sqrt_le_sqrt
      (by exact_mod_cast floor_le_cap hη hu n))

include hpos hdyad in
private theorem normalized_second_small (w f : ℕ → ℝ) {a : ℝ}
    (hw : Tendsto (fun n => w n / cappedMoment μ (√n)) atTop (𝓝 a))
    (hw₀ : ∀ n, 0 ≤ w n) (hf₀ : ∀ n, 0 ≤ f n)
    (hcomp : ∀ m n : ℕ, m ≤ n → f n ≤ m * w n + n * (w n - w m)) :
    Tendsto (fun n : ℕ => f n / (n * cappedMoment μ (√n))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · exact Eventually.of_forall fun n => hb.trans_le (div_nonneg (hf₀ n)
      (mul_nonneg (Nat.cast_nonneg _) (cappedMoment_nonneg μ (sqrt_nonneg _))))
  let η := min 1 (b / (|a|+1))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hu : η ≤ 1 := min_le_left _ _
  have hsmall : η * a < b := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (le_abs_self a) (lt_add_one _)) hη) ?_
    exact (le_div_iff₀ (by positivity : 0 < |a| + 1)).mp (min_le_right _ _)
  let m := fun n : ℕ => ⌊η*n⌋₊
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hη)
  have hratio : Tendsto (fun n => w (m n) / cappedMoment μ (√n)) atTop (𝓝 a) := by
    have hh := (hw.comp hm).mul (cappedMoment_fraction μ hpos hdyad hη hu)
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    exact div_mul_div_cancel₀ (cappedMoment_pos μ (show 0 < √(m n:ℝ) by positivity)).ne'
  have ht := ((hw.const_mul η).add (hw.sub hratio)).eventually
    (gt_mem_nhds (show η*a + (a-a) < b by simpa using hsmall))
  filter_upwards [ht, eventually_gt_atTop (0:ℕ)] with n hn hn₀
  refine lt_of_le_of_lt ?_ hn
  have hdn := cappedMoment_pos μ (show 0 < √(n:ℝ) by positivity)
  have hnn : 0 < (n:ℝ) := by positivity
  have hh := hcomp (m n) n (floor_le_cap hη hu n)
  have hle : (m n:ℝ) ≤ η * n := Nat.floor_le (by positivity)
  refine le_trans (div_le_div_of_nonneg_right
    (hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hle (hw₀ n)) _)) (by positivity)) ?_
  exact le_of_eq (by field_simp)

private theorem drift_abs (d : Gap) : |2*d.val| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [d.property.1, d.property.2]

theorem integrated_heat_compare {m n : ℕ} (hm : m ≤ n) :
    (∫ d : Gap, heatCappedWorkSq (2*d.val) n ∂μ) ≤
      m * (∫ d : Gap, heatCappedWork (2*d.val) n ∂μ) +
      n * ((∫ d : Gap, heatCappedWork (2*d.val) n ∂μ) -
           (∫ d : Gap, heatCappedWork (2*d.val) m ∂μ)) := by
  have hn := heatProfile_integrable μ (continuous_heatCappedWork n)
  have hk := heatProfile_integrable μ (continuous_heatCappedWork m)
  have hdiff : Integrable (fun d : Gap =>
      heatCappedWork (2*d.val) n - heatCappedWork (2*d.val) m) μ := hn.sub hk
  have hh := integral_mono (heatProfile_integrable μ (continuous_heatCappedWorkSq n))
    ((hn.const_mul (m:ℝ)).add (hdiff.const_mul (n:ℝ)))
    (fun d => heatCappedWorkSq_le (drift_abs d) hm)
  simp only [Pi.add_apply] at hh
  rw [integral_add (hn.const_mul _) (hdiff.const_mul _),
    integral_const_mul, integral_const_mul, integral_sub hn hk] at hh
  exact hh

include hinf hpos hdyad in
theorem heat_integrated_higher :
    Tendsto (fun n : ℕ => (∫ d : Gap, heatCappedWorkSq (2*d.val) n ∂μ) /
      (n * cappedMoment μ (√n))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (∫ d : Gap, heatCappedFourth (2*d.val) n ∂μ) /
      (n * cappedMoment μ (√n))) atTop (𝓝 0) := by
  have h (n : ℕ) : 0 ≤ (∫ d : Gap, heatCappedFourth (2*d.val) n ∂μ) ∧
      (∫ d : Gap, heatCappedFourth (2*d.val) n ∂μ) ≤
      ∫ d : Gap, heatCappedWorkSq (2*d.val) n ∂μ :=
    ⟨integral_nonneg (fun d => (heatCappedFourth_bounds (drift_abs d) n).1),
      integral_mono (heatProfile_integrable μ (continuous_heatCappedFourth n))
        (heatProfile_integrable μ (continuous_heatCappedWorkSq n))
        (fun d => (heatCappedFourth_bounds (drift_abs d) n).2)⟩
  have hw := (heat_integrated μ hinf hpos hdyad).1
  have hc := normalized_second_small μ hpos hdyad
    (fun n => ∫ d : Gap, heatCappedWork (2*d.val) n ∂μ)
    (fun n => ∫ d : Gap, heatCappedWorkSq (2*d.val) n ∂μ) hw
    (fun n => integral_nonneg fun d => (heatCapped_bounds (drift_abs d) n).1.trans
      (heatCapped_bounds (drift_abs d) n).2)
    (fun n => (h n).1.trans (h n).2) (fun _ _ hm => integrated_heat_compare μ hm)
  have hd (n : ℕ) : 0 ≤ n * cappedMoment μ (√n) :=
    mul_nonneg (Nat.cast_nonneg _) (cappedMoment_nonneg μ (sqrt_nonneg _))
  exact ⟨hc, squeeze_zero (fun n => div_nonneg (h n).1 (hd n))
    (fun n => div_le_div_of_nonneg_right (h n).2 (hd n)) hc⟩

end ThresholdHC.SharpConstants
end
