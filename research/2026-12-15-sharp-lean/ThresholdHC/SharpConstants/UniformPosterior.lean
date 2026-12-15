import ThresholdHC.Genie.UniformMoments
import ThresholdHC.SharpConstants.BoundaryScore
import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.Modulus
import ThresholdHC.SharpConstants.TreeDual

/-!
# Word probabilities under the uniform gap law

The CDF hypothesis gives the full pushforward measure of the gap.
Averaging over the fair sign then gives Lebesgue measure on [0,1] for
the coin's head probability. We use the elementary beta recurrence for
each specific word, without a binomial multiplicity.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.Genie (uniformMonomial uniformMoment uniformMonomial_continuous
  uniformMoment_pos uniformMoment_balance)

/-- The normalized length measure on the actual space of gaps. -/
theorem uniform_gap_probability :
    IsProbabilityMeasure ((2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume) := by
  constructor
  rw [Measure.smul_apply]
  change 2 * (Measure.comap (Subtype.val : Ioc (0:ℝ) (1/2) → ℝ) volume) univ = 1
  rw [comap_subtype_coe_apply measurableSet_Ioc, image_univ, Subtype.range_coe, Real.volume_Ioc]
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

theorem uniform_gap_cdf (x : ℝ) (hx : 0 < x) (hhalf : x ≤ 1/2) :
    gapCDF ((2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume) x = 2 * x := by
  rw [gapCDF, measureReal_ennreal_smul_apply, measureReal_def]
  change ENNReal.toReal 2 * ((Measure.comap (Subtype.val : Ioc (0:ℝ) (1/2) → ℝ) volume)
    {d | d.val ≤ x}).toReal = _
  rw [comap_subtype_coe_apply measurableSet_Ioc]
  have h : Subtype.val '' {d : Ioc (0:ℝ) (1/2) | d.val ≤ x} = Ioc 0 x := by
    ext y
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨d.property.1, hd⟩
    · intro hy
      exact ⟨⟨y, hy.1, hy.2.trans hhalf⟩, hy.2, rfl⟩
  rw [h, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.le]
  norm_num

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hu : ∀ x : ℝ, 0 < x → x ≤ 1/2 → gapCDF μ x = 2 * x)
include hu

theorem uniform_gap_map :
    μ.map (Subtype.val : Gap → ℝ) = (2 : ℝ≥0∞) • volume.restrict (Ioc (0:ℝ) (1/2)) := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic]
  have hi : Iic x ∩ Ioc (0 : ℝ) (1/2) = Ioc 0 (min x (1/2)) := by
    ext d
    simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
    tauto
  rw [hi, Real.volume_Ioc, sub_zero]
  change μ {d : Gap | d.val ≤ x} = 2 * ENNReal.ofReal (min x (1/2))
  rcases le_or_gt x 0 with hx|hx
  · have he : {d : Gap | d.val ≤ x} = ∅ := by
      ext d
      simp only [mem_ofPred_eq, notMem_empty, iff_false]
      exact not_le.mpr (hx.trans_lt d.property.1)
    rw [he, measure_empty, ENNReal.ofReal_eq_zero.mpr ((min_le_left _ _).trans hx), mul_zero]
  · have he : {d : Gap | d.val ≤ x} = {d : Gap | d.val ≤ min x (1/2)} := by
      ext d
      simp only [mem_ofPred_eq, le_min_iff, d.property.2, and_true]
    have hm := hu _ (lt_min hx (by norm_num : (0 : ℝ) < 1 / 2)) (min_le_right _ _)
    rw [he, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    unfold gapCDF Measure.real at hm
    rw [hm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

theorem uniform_gap_integral {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ d : Gap, f d.val ∂μ) = 2 * ∫ x in (0:ℝ)..1/2, f x := by
  rw [← integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable,
    uniform_gap_map μ hu, integral_smul_measure, intervalIntegral.integral_of_le (by norm_num)]
  norm_num

theorem uniform_fair_integral {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ d : Gap, (f (1/2 + d.val) + f (1/2 - d.val)) / 2 ∂μ) =
      ∫ p in (0:ℝ)..1, f p := by
  have hp : Continuous (fun x : ℝ => f (1/2+x)) := hf.comp (continuous_const.add continuous_id)
  have hm : Continuous (fun x : ℝ => f (1/2-x)) := hf.comp (continuous_const.sub continuous_id)
  rw [integral_div, uniform_gap_integral μ hu (f := fun x => f (1/2 + x) + f (1/2 - x)) (hp.add hm).measurable,
    intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hm.intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_left, intervalIntegral.integral_comp_sub_left]
  norm_num only [add_zero, sub_zero, sub_self, show (1/2:ℝ)+1/2 = 1 by norm_num]
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 (1/2)) (hf.intervalIntegrable (1/2) 1)]
  ring

theorem uniform_wordProb_moment (n k : ℕ) :
    wordProb μ n k = uniformMoment k (n-k) := by
  refine Eq.trans ?_ (uniform_fair_integral μ hu (uniformMonomial_continuous k (n-k)))
  apply integral_congr_ae
  refine ae_of_all _ fun d => ?_
  simp only [uniformMonomial, wordMass, show 1 - (1/2 + d.val) = 1/2 - d.val by ring,
    show 1 - (1/2 - d.val) = 1/2 + d.val by ring]

theorem uniform_wordProb_pos (n k : ℕ) : 0 < wordProb μ n k := by
  rw [uniform_wordProb_moment μ hu]
  exact uniformMoment_pos _ _

theorem uniform_wordProb_balance {n k : ℕ} (hk : k < n) :
    ((n : ℝ) - k) * wordProb μ n (k+1) = ((k : ℝ) + 1) * wordProb μ n k := by
  rw [uniform_wordProb_moment μ hu, uniform_wordProb_moment μ hu]
  have he : n - (k+1) + 1 = n - k := by omega
  have hc : ((n - (k+1) : ℕ) : ℝ) + 1 = n - (k : ℝ) := by
    rw [← Nat.cast_add_one, he, Nat.cast_sub hk.le]
  have h := uniformMoment_balance k (n - (k+1))
  rw [he, hc] at h
  exact h.symm

open Filter
open scoped Topology

omit [IsProbabilityMeasure μ] in
theorem uniform_gap_linear :
    Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  rw [hu x hx.1 hx.2, mul_div_cancel_right₀ _ hx.1.ne']

/-- The uniform gap law satisfies all critical-law hypotheses used by
the lower bound, including divergence of its inverse moment. -/
theorem uniform_gap_critical :
    (¬ Integrable (fun d : Gap => 1 / d.val) μ) ∧
    (∀ x : ℝ, 0 < x → 0 < gapCDF μ x) ∧
    Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    have hlim := cappedMoment_log μ (uniform_gap_linear μ hu)
    have h0 := (tendsto_const_nhds (x := ∫ d : Gap, 1 / d.val ∂μ)).div_atTop Real.tendsto_log_atTop
    have h : (2 : ℝ) ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim h0 ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact div_le_div_of_nonneg_right
        (integral_mono (cappedMoment_integrable μ (by linarith : 0 ≤ t)) hi
          (fun _ => min_le_right _ _)) (Real.log_pos ht).le
    norm_num at h
  · intro x hx
    have hp : 0 < min x (1/2) := lt_min hx (by norm_num)
    refine lt_of_lt_of_le ?_ (gapCDF_mono μ (min_le_left x (1/2)))
    rw [hu _ hp (min_le_right _ _)]
    positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4)] with x hx
    obtain ⟨hp, hl⟩ := hx
    rw [hu _ (by positivity : 0 < 2 * x) (by linarith), hu x hp (by linarith),
      mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) * x ≠ 0)]

end ThresholdHC.SharpConstants
end

/-!
# An exact discrete lower-bound identity for uniform gaps

No local central limit theorem or Gaussian tail comparison is needed here.
For a fixed length, replacing one tail by a head adds the sum of the two
word masses to the unnormalized signed inverse-drift integral. The beta
moment recurrence then yields the very same table used by the heat walk.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hu : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → gapCDF μ x = 2 * x)

theorem signed_difference (n k : ℕ) (hk : k < n) (d : Gap) :
    wordSigned n (k+1) d * (1/(2*d.val)) - wordSigned n k d * (1/(2*d.val)) =
    wordMass n (k+1) d + wordMass n k d := by
  have hd := d.property.1
  unfold wordSigned wordMass
  rw [show n-k = n-(k+1)+1 by omega]
  simp only [pow_succ]
  field_simp
  ring

include hu

theorem uniform_posterior_step {n k : ℕ} (hk : k < n) :
    ((k:ℝ)+1) * fullPosterior μ n (k+1) =
      ((n:ℝ)-k) * fullPosterior μ n k + ((n:ℝ)+1) := by
  have eqn (j : ℕ) : wordProb μ n j * fullPosterior μ n j =
      ∫ d, wordSigned n j d * (1/(2*d.val)) ∂μ := by
    rw [fullPosterior, mul_div_cancel₀ _ (uniform_wordProb_pos μ hu n j).ne']
  have h : wordProb μ n (k+1) * fullPosterior μ n (k+1) -
      wordProb μ n k * fullPosterior μ n k = wordProb μ n (k+1) + wordProb μ n k := by
    rw [eqn, eqn, ← integral_sub (integrable_fullPosterior μ n _ hk)
        (integrable_fullPosterior μ n _ hk.le),
      wordProb, wordProb, ← integral_add (integrable_wordMass μ _ _) (integrable_wordMass μ _ _)]
    exact integral_congr_ae (ae_of_all _ (signed_difference n k hk))
  apply mul_left_cancel₀ (uniform_wordProb_pos μ hu n k).ne'
  linear_combination ((n:ℝ)-k) * h +
    (1 - fullPosterior μ n (k+1)) * uniform_wordProb_balance μ hu hk

private theorem uniform_posterior_index (s l : ℕ) :
    fullPosterior μ (2*l+s) (l+s) = (((2*l+s:ℕ):ℝ)+1) * heatQ (2*l+s) s := by
  induction s using Nat.twoStepInduction generalizing l with
  | zero =>
    simp only [Nat.add_zero, fullPosterior, heatQ, wordSigned, show 2*l-l=l by omega]
    simp [mul_comm]
  | one =>
    have he (d : Gap) : wordSigned (2*l+1) (l+1) d * (1 / (2*d.val)) =
        wordMass (2*l+1) (l+1) d := by
      have hd := d.property.1
      unfold wordSigned wordMass
      rw [show 2*l+1-(l+1)=l by omega]
      simp only [pow_succ]
      field_simp
      ring
    rw [fullPosterior, heatQ, mul_div_cancel₀ _ (by positivity)]
    simp_rw [he]
    exact div_self (uniform_wordProb_pos μ hu _ _).ne'
  | more s ih _ =>
    let n := 2*l+(s+2)
    let k := l+(s+1)
    have h := uniform_posterior_step μ hu (n := n) (k := k) (by unfold k n; omega)
    have hh := ih (l+1)
    rw [show 2*(l+1)+s = n by unfold n; omega, show l+1+s = k by unfold k; omega] at hh
    rw [hh] at h
    change fullPosterior μ n (k+1) = ((n:ℝ)+1) * heatQ n (s+2)
    rw [heatQ, ← mul_div_assoc, eq_div_iff (by positivity)]
    have e₁ : (n:ℝ)+s+2 = 2*((k:ℝ)+1) := by unfold n k; push_cast; ring
    have e₂ : (n:ℝ)-s = 2*((n:ℝ)-k) := by unfold n k; push_cast; ring
    rw [e₁,e₂]
    linear_combination 2 * h

theorem uniform_posterior_identity (n k : ℕ) (hk : k ≤ n) (hle : n-k ≤ k) :
    fullPosterior μ n k = (n+1 : ℝ) * heatQ n (k - (n-k)) := by
  have h := uniform_posterior_index μ hu (k - (n-k)) (n-k)
  rw [show 2*(n-k)+(k-(n-k)) = n by omega, show n-k+(k-(n-k))=k by omega] at h
  exact h

theorem uniform_posterior_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
      |wordPosterior μ (bandDirection r τ) n k| ≤ (1/davisAlpha+ε)*√n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (uniform_envelope_eventually hε)
  have he : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ n < N, ∀ k ≤ n, ∀ r : ℝ,
      |wordPosterior μ (bandDirection r τ) n k| < ε := by
    apply (eventually_all_finite (finite_Iio N)).2
    intro n _
    apply (eventually_all_finite (finite_Iic n)).2
    intro k hk
    exact bandPosterior_small μ n k hk ε hε
  obtain ⟨τ,hτ,ht⟩ := (he.and self_mem_nhdsWithin).exists
  refine ⟨τ,ht,fun r _ _ n k hn hk => ?_⟩
  rcases lt_or_ge n N with h|h
  · have hs : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
    have ha := davisAlpha_pos
    exact (hτ n h k hk r).le.trans ((le_add_of_nonneg_left (by positivity :
      0 ≤ 1 / davisAlpha)).trans (le_mul_of_one_le_right (by positivity) hs))
  · refine (bandPosterior_le_full μ r τ n k hk).trans ?_
    rw [uniform_posterior_identity μ hu n _ (by omega) (by omega)]
    exact hN n h _ (by omega)

end ThresholdHC.SharpConstants
end
