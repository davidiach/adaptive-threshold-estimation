import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.FiniteBound
import ThresholdHC.SharpConstants.FiniteMinimax
import ThresholdHC.SharpConstants.HeatMoments
import ThresholdHC.SharpConstants.UniformPosterior

/-!
# Uniform drift with a positive lower cutoff

The law is conditioning the uniform gap on 2D > δ. The endpoints have
zero mass. The interval formula also identifies the normalization and
the finite inverse moment.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Truncated
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

abbrev uniform : Measure Gap :=
  (2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume

attribute [local instance] uniform_gap_probability

def law (δ : ℝ) : Measure Gap :=
  ENNReal.ofReal (1-δ)⁻¹ • uniform.restrict {d | δ/2 < d.val}

def invMean (δ : ℝ) := ∫ d : Gap, d.val⁻¹ ∂law δ

private theorem retained_measurable (δ : ℝ) :
    MeasurableSet {d : Gap | δ/2 < d.val} :=
  measurableSet_lt measurable_const measurable_subtype_coe

theorem probability {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) : IsProbabilityMeasure (law δ) := by
  constructor
  have he : uniform.real {d : Gap | δ/2 < d.val} = 1-δ := by
    have hc : {d : Gap | δ/2 < d.val} = {d : Gap | d.val ≤ δ/2}ᶜ := by
      ext d; simp
    rw [hc,measureReal_compl (measurableSet_le measurable_subtype_coe measurable_const),
      probReal_univ]
    have h : gapCDF uniform (δ/2) = 2*(δ/2) :=
      uniform_gap_cdf _ (by positivity) (by linarith)
    unfold gapCDF at h
    linarith
  have hs : 0 < 1-δ := by linarith
  rw [law,Measure.smul_apply,Measure.restrict_apply_univ,← ofReal_measureReal,he,
    smul_eq_mul,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one]

theorem retained {δ : ℝ} : ∀ᵐ d : Gap ∂law δ, δ/2 < d.val :=
  Measure.ae_smul_measure (ae_restrict_mem (retained_measurable δ)) _

theorem integrable_inv {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    Integrable (fun d : Gap => d.val⁻¹) (law δ) := by
  let _ := probability hd hu
  refine (integrable_const ((δ/2)⁻¹)).mono' (by fun_prop) ?_
  filter_upwards [retained] with d h
  rw [Real.norm_of_nonneg (inv_nonneg.mpr d.property.1.le)]
  exact inv_anti₀ (by positivity) h.le

theorem integral_gap {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ d : Gap, f d.val ∂law δ) = (1-δ)⁻¹ * (2 * ∫ t in (δ/2)..(1/2), f t) := by
  have hi : Ioc (0:ℝ) (1/2) ∩ Ioi (δ/2) = Ioc (δ/2) (1/2) := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor <;> intro h <;> constructor <;> grind
  have hs : 0 < 1-δ := by linarith
  rw [law,integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    ← integral_indicator (retained_measurable δ)]
  have he : {d : Gap | δ/2 < d.val}.indicator (fun d => f d.val) =
      fun d : Gap => (Ioi (δ/2)).indicator f d.val := by
    funext d; simp [Set.indicator]
  rw [he,uniform_gap_integral uniform uniform_gap_cdf (hf.indicator measurableSet_Ioi),
    intervalIntegral.integral_of_le (by norm_num),setIntegral_indicator measurableSet_Ioi,
    hi,intervalIntegral.integral_of_le (by linarith)]

theorem integral_drift {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ d : Gap, f (2*d.val) ∂law δ) = (1-δ)⁻¹ * ∫ x in δ..1, f x := by
  rw [integral_gap hd hu (f := fun t => f (2*t)) (hf.comp (by fun_prop)),
    intervalIntegral.mul_integral_comp_mul_left,show 2*(δ/2)=δ by ring]
  norm_num

theorem invMean_eq {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    invMean δ = 2*log (1/δ)/(1-δ) := by
  rw [invMean,integral_gap hd hu (f := fun x => x⁻¹) (by fun_prop),
    integral_inv_of_pos (by positivity) (by norm_num),show (1/2:ℝ)/(δ/2) = 1/δ by ring]
  ring

theorem invMean_tendsto : Tendsto invMean (𝓝[>] 0) atTop := by
  have ht := tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with δ h
  rw [invMean_eq h.1 h.2,one_div,log_inv,le_div_iff₀ (sub_pos.mpr h.2)]
  have hn := Real.log_neg h.1 h.2
  change -log δ * (1-δ) ≤ _
  nlinarith [h.1]

end ThresholdHC.SharpConstants.Truncated
end

/-!
# Monotonicity of the likelihood ratio in Section 9

For a fixed nonnegative balance s, R is tanh(s atanh x)/x in the
interior. Its addition formula gives a proof valid up to x = 1,
including words whose likelihood at this endpoint is zero.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Truncated
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

def ratio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | s+1, x => (1 + ratio s x) / (1 + x^2 * ratio s x)

theorem ratio_nonneg (s : ℕ) (x : ℝ) : 0 ≤ ratio s x := by
  induction s with
  | zero => simp [ratio]
  | succ s ih => rw [ratio]; positivity

theorem ratio_antitone (s : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    ratio s y ≤ ratio s x := by
  induction s with
  | zero => simp [ratio]
  | succ s ih =>
    have hp := ratio_nonneg s x
    have hq := ratio_nonneg s y
    rw [ratio,ratio]
    calc
      _ ≤ (1+ratio s y) / (1+x^2*ratio s y) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) hq) _)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq := pow_le_one₀ hx (hxy.trans hy) (n := 2)
        linarith only [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr ih)]

private theorem ratio_eq (s : ℕ) (d : Gap) :
    (1/2+d.val)^s - (1/2-d.val)^s =
      2*d.val * ratio s (2*d.val) * ((1/2+d.val)^s + (1/2-d.val)^s) := by
  induction s with
  | zero => simp [ratio]
  | succ s ih =>
    have hr := ratio_nonneg s (2*d.val)
    have hd : 0 < 1+(2*d.val)^2*ratio s (2*d.val) := by positivity
    rw [ratio,pow_succ,pow_succ]
    field_simp
    linear_combination (1-(2*d.val)^2) * ih

theorem ratio_signed (n k : ℕ) (h : n-k ≤ k) (d : Gap) :
    wordSigned n k d * (1/(2*d.val)) =
      wordMass n k d * ratio (k-(n-k)) (2*d.val) := by
  have hd := d.property.1
  let m := n-k
  let s := k-m
  have hpow (z : ℝ) : z^k = z^m*z^s := by rw [←pow_add,show m+s=k by omega]
  change ((1/2+d.val)^k * (1/2-d.val)^m - (1/2-d.val)^k * (1/2+d.val)^m)/2 *
    (1/(2*d.val)) =
    ((1/2+d.val)^k * (1/2-d.val)^m + (1/2-d.val)^k * (1/2+d.val)^m)/2 * ratio s (2*d.val)
  rw [hpow,hpow]
  field_simp
  linear_combination (1/2-d.val)^m * ratio_eq s d

private theorem signed_band_integrable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (n k : ℕ) (hk : k ≤ n) (r τ : ℝ) :
    Integrable (fun d => wordSigned n k d * bandDirection r τ d) μ := by
  have hm : Measurable (fun d : Gap => 2*d.val) := by fun_prop
  have hs : MeasurableSet {d : Gap | r ≤ 2*d.val ∧ 2*d.val ≤ τ} :=
    (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  convert (integrable_fullPosterior μ n k hk).indicator hs using 1
  ext d
  simp [bandDirection,Set.indicator,mul_ite]

theorem band_zero_limit (μ : Measure Gap) [IsProbabilityMeasure μ]
    (n k : ℕ) (hk : k ≤ n) (τ : ℝ) :
    Tendsto (fun r => wordPosterior μ (bandDirection r τ) n k)
      (𝓝[>] 0) (𝓝 (wordPosterior μ (bandDirection 0 τ) n k)) := by
  unfold wordPosterior
  apply Tendsto.div_const
  refine tendsto_integral_filter_of_dominated_convergence
    (fun d => |wordSigned n k d * (1/(2*d.val))|)
    (Eventually.of_forall fun r => (signed_band_integrable μ n k hk r τ).aestronglyMeasurable)
    ?_ (integrable_fullPosterior μ n k hk).abs ?_
  · exact Eventually.of_forall fun r => ae_of_all _ fun d => by
      rw [Real.norm_eq_abs]
      unfold bandDirection
      split_ifs
      · exact le_rfl
      · rw [mul_zero,abs_zero]; exact abs_nonneg _
  · refine ae_of_all _ fun d => tendsto_const_nhds.congr' ?_
    have hd : 0 < 2*d.val := by linarith [d.property.1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
    change r < 2*d.val at hr
    simp [bandDirection,hr.le,hd.le]

/-- Restricting to drift above δ preserves an upper bound on the posterior
for the direction with just an upper cutoff. -/
theorem posterior_restrict (μ : Measure Gap) [IsProbabilityMeasure μ]
    {δ τ C : ℝ} (hd : 0 < δ) (hu : δ < 1) (ht : δ < τ) (hc : 0 ≤ C)
    (n k : ℕ) (hk : k ≤ n) (hl : n-k ≤ k)
    (hp : 0 < wordProb μ n k) (hb : wordPosterior μ (bandDirection 0 τ) n k ≤ C) :
    (∫ d : Gap in {d | δ/2 < d.val}, wordSigned n k d * bandDirection δ τ d ∂μ) ≤
      C * ∫ d : Gap in {d | δ/2 < d.val}, wordMass n k d ∂μ := by
  let S := {d : Gap | δ/2 < d.val}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
  let F := fun d : Gap => wordSigned n k d * bandDirection 0 τ d - C * wordMass n k d
  have hi : Integrable F μ :=
    (signed_band_integrable μ n k hk 0 τ).sub ((integrable_wordMass μ n k).const_mul C)
  have he : (∫ d in S, wordSigned n k d * bandDirection δ τ d ∂μ) =
      ∫ d in S, wordSigned n k d * bandDirection 0 τ d ∂μ := by
    refine setIntegral_congr_fun hs fun d h => ?_
    change δ/2 < d.val at h
    simp [bandDirection,show δ ≤ 2*d.val by linarith,show 0 ≤ 2*d.val by linarith]
  rw [he,← integral_const_mul,← sub_nonpos,← integral_sub
    (signed_band_integrable μ n k hk 0 τ).integrableOn
    ((integrable_wordMass μ n k).const_mul C).integrableOn]
  change (∫ d in S, F d ∂μ) ≤ 0
  rcases le_total (ratio (k-(n-k)) δ) C with h|h
  · apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hs] with d hd'
    change δ/2 < d.val at hd'
    unfold F bandDirection
    split_ifs
    · rw [ratio_signed n k hl,mul_comm C]
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        ((ratio_antitone _ hd.le (by linarith : δ ≤ 2*d.val) (by linarith [d.property.2])).trans h)
        (wordMass_nonneg n k d))
    · rw [mul_zero]
      exact sub_nonpos.mpr (mul_nonneg hc (wordMass_nonneg _ _ _))
  · have hlo : 0 ≤ ∫ d in Sᶜ, F d ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem hs.compl] with d hd'
      change ¬δ/2 < d.val at hd'
      have h₀ : 0 ≤ 2*d.val := by linarith [d.property.1]
      unfold F bandDirection
      rw [ite_eq_left ⟨h₀,by linarith⟩,ratio_signed n k hl,mul_comm C]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (h.trans (ratio_antitone _ h₀ (by linarith) hu.le)) (wordMass_nonneg n k d))
    have htot : (∫ d, F d ∂μ) ≤ 0 := by
      rw [integral_sub (signed_band_integrable μ n k hk 0 τ)
        ((integrable_wordMass μ n k).const_mul C),integral_const_mul,sub_nonpos]
      exact (div_le_iff₀ hp).mp hb
    linarith only [htot,hlo,integral_add_compl hs hi]

end ThresholdHC.SharpConstants.Truncated
end

/-!
# A uniform one-coin information bound under lower truncation

For a fixed upper cutoff τ, pass to zero lower cutoff under the full
uniform law. Conditioning on 2D > δ preserves the bound at every depth.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Truncated
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)
attribute [local instance] uniform_gap_probability

private theorem posterior_pos_side {δ τ C : ℝ} (hd : 0 < δ) (hu : δ < 1)
    (ht : δ < τ) (hc : 0 ≤ C) (n k : ℕ) (hk : k ≤ n) (hl : n-k ≤ k)
    (hb : wordPosterior uniform (bandDirection 0 τ) n k ≤ C) :
    |wordPosterior (law δ) (bandDirection δ τ) n k| ≤ C := by
  have hpos : 0 ≤ ∫ d, wordSigned n k d * bandDirection δ τ d ∂law δ := by
    refine integral_nonneg fun d => mul_nonneg (wordSigned_nonneg _ _ hl _) ?_
    have hp := d.property.1
    unfold bandDirection
    split_ifs <;> positivity
  rw [wordPosterior,abs_of_nonneg (div_nonneg hpos (wordProb_nonneg _ _ _))]
  rcases (wordProb_nonneg (law δ) n k).eq_or_lt with he|he
  · rw [←he,div_zero]; exact hc
  apply (div_le_iff₀ he).mpr
  have hr := posterior_restrict uniform hd hu ht hc n k hk hl
    (uniform_wordProb_pos uniform uniform_gap_cdf n k) hb
  rw [wordProb,law,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hr ENNReal.toReal_nonneg

theorem information_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → δ < τ →
      oneCoinJ (law δ) (bandDirection δ τ) ≤ (1/davisAlpha+ε)^2 := by
  obtain ⟨τ,hτ,ht⟩ := uniform_posterior_bound uniform uniform_gap_cdf ε hε
  refine ⟨τ,hτ,fun δ hd hu hdt => ?_⟩
  let _ := probability hd hu
  refine oneCoinJ_le_of_posterior _ (bandDirection_bound hd τ) ?_
  intro n k hn hk
  let C := (1/davisAlpha+ε)*√n
  have hc : 0 ≤ C := by have := davisAlpha_pos; unfold C; positivity
  have h (j : ℕ) (hj : j ≤ n) (hl : n-j ≤ j) :
      |wordPosterior (law δ) (bandDirection δ τ) n j| ≤ C := by
    refine posterior_pos_side hd hu hdt hc n j hj hl ?_
    apply le_of_tendsto (band_zero_limit uniform n j hj τ)
    filter_upwards [Ioo_mem_nhdsGT hτ] with r hr
    exact (le_abs_self _).trans (ht r hr.1 hr.2 n j hn hj)
  rcases le_total (n-k) k with hl|hl
  · exact h k hk hl
  have hi := h (n-k) (by omega) (by omega)
  simpa only [wordPosterior,wordSigned_reflected n k hk,neg_mul,integral_neg,neg_div,abs_neg,
    wordProb_reflected (law δ) n k hk] using hi

theorem band_mean_lower {δ τ : ℝ} (hd : 0 < δ) (hu : δ < 1) (ht : 0 < τ) :
    invMean δ/2 - 1/τ ≤ ∫ d, bandDirection δ τ d ∂law δ := by
  let _ := probability hd hu
  have hi := (integrable_inv hd hu).div_const 2
  have hb : Integrable (bandDirection δ τ) (law δ) := by
    refine (integrable_const (1/δ)).mono' (bandDirection_measurable δ τ).aestronglyMeasurable ?_
    exact ae_of_all _ (fun d => by rw [Real.norm_eq_abs]; exact bandDirection_bound hd τ d)
  have he : (∫ d : Gap, d.val⁻¹/2 - 1/τ ∂law δ) = invMean δ/2 - 1/τ := by
    rw [integral_sub hi (integrable_const _),integral_div,integral_const,probReal_univ,one_smul]
    rfl
  rw [← he]
  apply integral_mono_ae (hi.sub (integrable_const _)) hb
  filter_upwards [retained] with d h
  have hp := d.property.1
  change d.val⁻¹/2 - 1/τ ≤ _
  rw [show d.val⁻¹/2 = 1/(2*d.val) by ring]
  unfold bandDirection
  split_ifs with h'
  · exact sub_le_self _ (by positivity)
  · apply sub_nonpos.mpr
    exact one_div_le_one_div_of_le ht (by by_contra! h''; exact h' ⟨by linarith,h''.le⟩)

theorem dual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (invMean δ/2 - 1/τ)^2 / (4*(1/davisAlpha+ε)^2) ≤ (oneCoinDual (law δ)).toReal := by
  obtain ⟨τ,hτ,h⟩ := information_bound hε
  refine ⟨τ,hτ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hτ,Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    invMean_tendsto.eventually (eventually_ge_atTop (2*(1/τ)))] with δ ht hu hi
  let _ := probability hu.1 hu.2
  have hb := band_mean_lower hu.1 hu.2 hτ
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ invMean δ/2-1/τ) hb 2
  have ha := davisAlpha_pos
  have hfin := oneCoinDual_lt_top (law δ) (integrable_inv hu.1 hu.2)
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hfin.ne,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat]
  let v : {h : Gap → ℝ // Measurable h ∧ ∃ M : ℝ, ∀ d, |h d| ≤ M} :=
    ⟨bandDirection δ τ,bandDirection_measurable δ τ,_,bandDirection_bound hu.1 τ⟩
  unfold oneCoinDual
  refine le_trans ?_ (le_iSup _ v)
  exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hsq)
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal (h δ hu.1 hu.2 ht.2)) _)

end ThresholdHC.SharpConstants.Truncated
end

/-!
# Sharp dual upper bounds for large finite inverse moments

A logarithmic error in each one-coin heat moment can be absorbed into
an arbitrarily small multiple of the inverse moment and an additive
constant uniform over all gap laws.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Truncated
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

private theorem log_bound {K ε z : ℝ} (hK : 0 < K) (hε : 0 < ε) (hz : 0 < z) :
    K * log z ≤ ε*z + K^2/ε := by
  have he : log z = log (K/ε) + log (ε*z/K) := by
    rw [← log_mul (by positivity) (by positivity),show K/ε*(ε*z/K)=z by field_simp]
  rw [he]
  have h := add_le_add (log_le_sub_one_of_pos (by positivity : 0 < K/ε))
    (log_le_sub_one_of_pos (by positivity : 0 < ε*z/K))
  apply (mul_le_mul_of_nonneg_left h hK.le).trans
  field_simp
  nlinarith

private theorem heat_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (d : Gap) (N : ℕ),
      heatCappedWork (2*d.val) N ≤ (davisAlpha/davisBeta/2 + ε) * d.val⁻¹ + B ∧
      heatCappedSecond (2*d.val) N ≤ (davisAlpha*davisBeta/8 + ε) * d.val⁻¹ + B := by
  obtain ⟨K,hK,hm⟩ := heat_moments
  refine ⟨K^2/ε,by positivity,fun d N => ?_⟩
  have hd := d.property.1
  have hx : 0 < 2*d.val := by positivity
  have hu : 2*d.val ≤ 1 := by linarith [d.property.2]
  obtain ⟨hw,hs⟩ := hm _ hx hu
  rw [show 2/(2*d.val) = d.val⁻¹ by ring] at hw hs
  have ht := log_bound hK hε (inv_pos.mpr hd)
  have hc : 0 ≤ 2*d.val*√N := by positivity
  constructor
  · have h := (heatCappedWork_exp hx hu le_rfl hc).1
    rw [show davisAlpha/(davisBeta*(2*d.val)) = davisAlpha/davisBeta/2*d.val⁻¹ by ring] at hw
    linarith only [h,ht,(abs_le.mp hw).2]
  · have h := (heatCappedSecond_exp hx hu le_rfl hc).1
    rw [show davisAlpha*davisBeta/(4*(2*d.val)) = davisAlpha*davisBeta/8*d.val⁻¹ by ring] at hs
    linarith only [h,ht,(abs_le.mp hs).2]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

private theorem mean_limit {h : Gap → ℝ} {M : ℝ} (hm : Measurable h) (hb : ∀ d, |h d| ≤ M) :
    Tendsto (fun N => ∫ d : Gap, heatCappedMean (2*d.val) N * h d ∂μ) atTop
      (𝓝 (1/2 * ∫ d, h d ∂μ)) := by
  rw [← integral_const_mul]
  let R := 1+4*exp 55
  have hr : 0 < R := by unfold R; positivity
  refine tendsto_integral_of_dominated_convergence (fun _ => (1/2 + R)*M)
    (fun N => ((show Measurable (fun d : Gap => heatCappedMean (2*d.val) N) by
      exact ((continuous_heatCappedMean N).comp
        (show Continuous (fun d : Gap => 2*d.val) by fun_prop)).measurable).mul hm).aestronglyMeasurable)
    (integrable_const _) (fun N => ae_of_all _ fun d => ?_) (ae_of_all _ fun d => ?_)
  · rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul _ (hb d) (abs_nonneg _) (by positivity)
    have h := heatCappedMean_bias (by linarith [d.property.1] : 0 < 2*d.val)
      (by linarith [d.property.2]) N
    have hu := mul_le_of_le_one_right hr.le (Real.exp_le_one_iff.mpr
      (show -((2*d.val*√(N:ℝ))^2)/8 ≤ 0 by
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
    have hh := abs_le.mp (h.trans hu)
    exact abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · have hd : 0 < 2*d.val := by linarith [d.property.1]
    have h' := (heat_calibration (show |2*d.val| ≤ 1 by
      rw [abs_of_pos hd]; linarith [d.property.2]) hd.ne').tendsto_sum_nat
    rw [ite_eq_left hd] at h'
    exact h'.mul_const (h d)

theorem dual_from_caps {W V : ℝ} (hv : 0 < V)
    (hw : ∀ N, (∫ d : Gap, heatCappedWork (2*d.val) N ∂μ) ≤ W)
    (hs : ∀ N, (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ) ≤ V) :
    oneCoinDual μ ≤ ENNReal.ofReal (W*V) := by
  unfold oneCoinDual
  apply iSup_le
  rintro ⟨h,hm,M,hb⟩
  have hj : 0 ≤ oneCoinJ μ h :=
    (show 0 ≤ 4 * (∫ d : Gap, d.val * h d ∂μ)^2 by positivity).trans (oneCoinJ_one_flip μ hb)
  let z := ∫ d, h d ∂μ
  let c := z / (2*V)
  have he : 2*c*(1/2*z) ≤ oneCoinJ μ h * W + c^2*V := by
    apply le_of_tendsto ((mean_limit μ hm hb).const_mul (2*c))
    exact Eventually.of_forall fun N => (heat_finite_pairing μ h hm ⟨M,hb⟩ N c).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hw N) hj)
        (mul_le_mul_of_nonneg_left (hs N) (sq_nonneg _)))
  unfold c at he
  field_simp at he
  change ENNReal.ofReal (z^2) / (4 * ENNReal.ofReal (oneCoinJ μ h)) ≤ _
  rw [ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inl (by finiteness)),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    mul_comm (ENNReal.ofReal (W*V)),← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hj)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [he])

/-- The constants in the affine envelopes do not depend on the law. -/
theorem dual_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      let inverseGap := ∫ d : Gap, d.val⁻¹ ∂μ
      (oneCoinDual μ).toReal ≤ ((davisAlpha/davisBeta/2 + ε)*inverseGap+B) *
        ((davisAlpha*davisBeta/8 + ε)*inverseGap+B) := by
  obtain ⟨B,hB,h⟩ := heat_bounds hε
  refine ⟨B,hB,fun ν hp hi => ?_⟩
  let _ : IsProbabilityMeasure ν := hp
  intro inverseGap
  have hI : 0 ≤ inverseGap := integral_nonneg (fun d => inv_nonneg.mpr d.property.1.le)
  have ha := davisAlpha_pos
  have hb := davisBeta_pos
  have haux (F : Gap → ℝ) (a : ℝ) (hn : ∀ d, 0 ≤ F d)
      (hle : ∀ d, F d ≤ a*d.val⁻¹+B) : (∫ d, F d ∂ν) ≤ a*inverseGap+B := by
    have hi' : Integrable (fun d : Gap => a*d.val⁻¹+B) ν := (hi.const_mul a).add (integrable_const _)
    apply (integral_mono_of_nonneg (ae_of_all _ hn) hi' (ae_of_all _ hle)).trans
    rw [integral_add (hi.const_mul a) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  have hnon (d : Gap) (N : ℕ) := heatCapped_bounds
    (show |2*d.val| ≤ 1 by rw [abs_of_pos (by linarith [d.property.1])]; linarith [d.property.2]) N
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (dual_from_caps ν (V := (davisAlpha*davisBeta/8+ε)*inverseGap+B)
      (W := (davisAlpha/davisBeta/2+ε)*inverseGap+B) (by positivity)
      (fun N => haux _ _ (fun d => (hnon d N).1.trans (hnon d N).2) (fun d => (h d N).1))
      (fun N => haux _ _ (fun d => (hnon d N).1) (fun d => (h d N).2)))).trans_eq ?_
  exact ENNReal.toReal_ofReal (by positivity)

end ThresholdHC.SharpConstants.Truncated
end

/-!
# Where the regimes meet

Section 9 takes the budget limit at each fixed cutoff first. The
subsequent cutoff limit is the critical coefficient normalized by the
squared inverse gap moment.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Truncated
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

/-- The corollary of Section 9 for uniform drift on [δ,1]. -/
theorem dual_limit :
    Tendsto (fun δ => (oneCoinDual (law δ)).toReal / (invMean δ)^2)
      (𝓝[>] 0) (𝓝 (davisAlpha^2/16)) := by
  have ha := davisAlpha_pos
  have hb := davisBeta_pos
  refine tendsto_order.2 ⟨fun l hl => ?_,fun u hu => ?_⟩
  · let F (e : ℝ) := (1/2)^2/(4*(1/davisAlpha+e)^2)
    have hc : ContinuousAt F 0 := by unfold F; fun_prop (disch := positivity)
    have h₀ : l < F 0 := by
      rw [show F 0 = davisAlpha^2/16 by unfold F; field_simp; ring]
      exact hl
    obtain ⟨ε,he,hε⟩ := (((hc.continuousWithinAt (s := Ioi (0:ℝ))).eventually
      (lt_mem_nhds h₀)).and self_mem_nhdsWithin).exists
    change 0 < ε at hε
    obtain ⟨τ,_,ht⟩ := dual_lower hε
    let G (z : ℝ) := (1/2-z)^2/(4*(1/davisAlpha+ε)^2)
    have hg : Continuous G := by unfold G;fun_prop
    have hg₀ : l < G 0 := by simpa [G,F] using he
    have ht' := (hg.tendsto 0).comp (invMean_tendsto.const_div_atTop (1/τ))
    filter_upwards [ht,ht'.eventually (lt_mem_nhds hg₀),
      invMean_tendsto.eventually (eventually_gt_atTop 0)] with δ hd hd' hi
    refine lt_of_lt_of_le hd' ?_
    apply le_trans _ (div_le_div_of_nonneg_right hd (sq_nonneg (invMean δ)))
    change G (1/τ/invMean δ) ≤ _
    unfold G
    apply le_of_eq
    field_simp
  · let F (e : ℝ) := (davisAlpha/davisBeta/2+e)*(davisAlpha*davisBeta/8+e)
    have hc : ContinuousAt F 0 := by unfold F;fun_prop
    have h₀ : F 0 < u := by
      rw [show F 0 = davisAlpha^2/16 by unfold F; field_simp; ring]
      exact hu
    obtain ⟨ε,he,hε⟩ := (((hc.continuousWithinAt (s := Ioi (0:ℝ))).eventually
      (gt_mem_nhds h₀)).and self_mem_nhdsWithin).exists
    change 0 < ε at hε
    obtain ⟨B,_,ht⟩ := dual_upper hε
    let G (z : ℝ) := F (ε+z)
    have hg : Continuous G := by unfold G F;fun_prop
    have hg₀ : G 0 < u := by simpa [G] using he
    have ht' := (hg.tendsto 0).comp (invMean_tendsto.const_div_atTop B)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),ht'.eventually (gt_mem_nhds hg₀),
      invMean_tendsto.eventually (eventually_gt_atTop 0)] with δ hd hd' hi
    refine lt_of_le_of_lt ?_ hd'
    have hbnd := ht (law δ) (probability hd.1 hd.2) (integrable_inv hd.1 hd.2)
    refine (div_le_div_of_nonneg_right hbnd (sq_nonneg (invMean δ))).trans_eq ?_
    change ((davisAlpha/davisBeta/2+ε)*invMean δ+B)*((davisAlpha*davisBeta/8+ε)*invMean δ+B) /
      (invMean δ)^2 = G (B/invMean δ)
    unfold G F
    field_simp
    ring

/-- At each fixed cutoff the two budget conventions share the limit
used in the outer limit above. -/
theorem inner_limits {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    let inverseGap := invMean δ
    let C := (oneCoinDual (law δ)).toReal
    Tendsto (fun b => b * (prefixMinimax (law δ) b)^2 / inverseGap^2) atTop (𝓝 (C/inverseGap^2)) ∧
    Tendsto (fun b => b * (hardTreeMinimax (law δ) b)^2 / inverseGap^2) atTop (𝓝 (C/inverseGap^2)) := by
  let _ := probability hd hu
  obtain ⟨_,_,_,_,_,hp,hh⟩ := finite_inverse_minimax (law δ) (integrable_inv hd hu)
  exact ⟨hp.div_const _,hh.div_const _⟩

end ThresholdHC.SharpConstants.Truncated
end
