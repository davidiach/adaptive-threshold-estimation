import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ThresholdHC.SharpConstants.HeatMoments
import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.Truncated

/-!
# Late exits of the heat walk in the finite inverse moment regime

The Davis approximation gives a uniform bounded error at every exit.
This proves both numerical exit inequalities beyond a common finite
depth, without requiring the degree-six propagation barriers.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real Filter
open scoped Topology

theorem heatSharp_beta : 0.574 ≤ davisBeta ∧ davisBeta ≤ 0.587 := by
  have ha : 1.707 ≤ davisAlpha ^ 2 ∧ davisAlpha ^ 2 ≤ 1.709 := by
    obtain ⟨hl,hu⟩ := davisAlpha_bounds
    constructor <;> nlinarith
  have h₁ : 0.797 ≤ √(2/π) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have h₂ : √(2/π) ≤ 0.8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,(div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d2])⟩
  have h₃ : 0.423 ≤ exp (-(davisAlpha^2/2)) := by
    apply le_trans _ (Real.exp_le_exp.mpr (show -0.855 ≤ -(davisAlpha^2/2) by linarith [ha.2]))
    have h := (abs_le.mp (Real.exp_bound (x := -0.855) (by norm_num)
      (n := 7) (by decide))).1
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  have h₄ : exp (-(davisAlpha^2/2)) ≤ 0.428 := by
    apply le_trans (Real.exp_le_exp.mpr (show -(davisAlpha^2/2) ≤ -0.853 by linarith [ha.1]))
    have h := (abs_le.mp (Real.exp_bound (x := -0.853) (by norm_num)
      (n := 7) (by decide))).2
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith
  unfold davisBeta
  constructor
  · exact (show (0.574:ℝ) ≤ 0.797*1.707*0.423 by norm_num).trans
      (mul_le_mul (mul_le_mul h₁ ha.1 (by norm_num) (by positivity)) h₃ (by norm_num) (by positivity))
  · exact (mul_le_mul (mul_le_mul h₂ ha.2 (by positivity) (by norm_num)) h₄
      (by positivity) (by norm_num)).trans (by norm_num)

/-- A sufficient local test for nonpositive paired residuals, indexed by
the zero-based number of the transition. -/
def heatSharpExit (n : ℕ) : Prop :=
  ∀ s : ℕ, s ≤ n+1 → s % 2 = (n+1) % 2 → heatMass (n+1) s < heatArrival n s →
    heatScore (n+1) s ^ 2 / 4 ≤ (11/125)*(n+1:ℝ) ∧
    (72/625+11/125)*(s:ℝ) ≤ (12/25)*heatScore (n+1) s

theorem heatSharpExit_eventually : ∀ᶠ n in atTop, heatSharpExit n := by
  obtain ⟨C,hC,h₁⟩ := heatScore_davis_exit
  obtain ⟨K,hK,h₂⟩ := heatExit_davis_bound
  have ht : Tendsto (fun n : ℕ => √(n+1:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (1000*(1+C+K))] with n hn
  change 1000*(1+C+K) ≤ √(n+1:ℝ) at hn
  intro s hs hp he
  have hr : 1 ≤ √(n+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
  have ht' : 0 ≤ √(n+1:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := abs_le.mp (h₁ n s hs hp he)
  have hα := mul_le_mul_of_nonneg_right davisAlpha_bounds.2.le ht'
  have hβ := mul_le_mul_of_nonneg_right heatSharp_beta.1 ht'
  have hβ' := mul_le_mul_of_nonneg_right heatSharp_beta.2 ht'
  have hsl : 0.57 * √(n+1:ℝ) ≤ heatScore (n+1) s := by linarith
  have hsu : heatScore (n+1) s ≤ 0.59 * √(n+1:ℝ) := by linarith
  have hsa : (s:ℝ) ≤ 1.31 * √(n+1:ℝ) := by
    linarith [(abs_le.mp (h₂ n s hs he)).2, div_le_self hK.le hr]
  constructor
  · have hh := pow_le_pow_left₀ (heatScore_bounds (n+1) s).1 hsu 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · linarith

private theorem heatSharp_stop_mono {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1)
    {n u v : ℕ} (hn : u+v=n+1) (h : v ≤ u) :
    heatStop x n v u ≤ heatStop x n u v := by
  have he : heatLike x v u ≤ heatLike x u v := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [heatLike,heatLike,pow_add,pow_add]
    have hm := pow_le_pow_left₀ (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1+x by linarith) s
    have hh := mul_nonneg (pow_nonneg (show 0 ≤ 1+x by linarith) v)
      (pow_nonneg (show 0 ≤ 1-x by linarith) v)
    linarith only [mul_le_mul_of_nonneg_left hm hh]
  rw [heatStop,heatStop,heatIncoming_eq _ _ _ _ hn,heatIncoming_eq _ _ _ _ (by omega),
    heatAbs_symm v u]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    ((heatMass_nonneg (n+1) _).trans (heatMass_le_arrival _ _)))
    (sub_nonneg.mpr (heatContinue_mem _ _).2)

/-- The residual corresponding to the constants a = 72/625, b = 11/125,
c = 12/25. Its first part is even under reflection of the balance, its
remaining terms have odd payments. -/
def heatSharpResidual (x : ℝ) (n : ℕ) : ℝ :=
  (heatPaidSq x n - heatExitProb x n * (n+1:ℝ)*(11/125))*x +
    heatDisplacement x n*(72/625+11/125) - heatPaid x n*(24/25)

theorem heatSharpResidual_nonpos {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1)
    {n : ℕ} (h : heatSharpExit n) : heatSharpResidual x n ≤ 0 := by
  have ha : |x| ≤ 1 := by rwa [abs_of_nonneg h0]
  have hc : heatPaidSq x n ≤ heatExitProb x n * (n+1:ℝ)*(11/125) := by
    rw [heatPaidSq,heatExitProb,←heatRow_mul,←heatRow_mul]
    refine heatRow_le fun u v hn => ?_
    have hp := heatStop_nonneg ha n u v hn
    rcases hp.eq_or_lt with he|he
    · simp [←he]
    have hh := (h (heatAbs u v) (by unfold heatAbs;omega) (by unfold heatAbs;omega)
      (heatStop_davis_exit ha hn he)).1
    rw [heatPay,div_pow,mul_pow]
    have hs : heatDir u v ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (heatDir_bound u v) 2
    linarith only [mul_le_mul_of_nonneg_left hh hp,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hp) (sq_nonneg (heatScore (n+1) (heatAbs u v)))]
  let F (u v : ℕ) := heatStop x n u v * ((u:ℝ)-v)*(72/625+11/125) -
    heatStop x n u v * heatPay (n+1) u v*(24/25)
  have hp (u v : ℕ) (hn : u+v=n+1) (hv : v ≤ u) : F u v + F v u ≤ 0 := by
    have hm := heatSharp_stop_mono h0 hx hn hv
    have hn' := heatStop_nonneg ha n v u (by omega)
    rcases hv.eq_or_lt with he|he
    · subst v
      simp [F,heatPay,heatDir]
    rcases (hn'.trans hm).eq_or_lt with he'|he'
    · simp [F,←he',show heatStop x n v u = 0 by linarith]
    have hs : heatAbs u v = u-v := by unfold heatAbs;omega
    have hu := (h (heatAbs u v) (by unfold heatAbs;omega) (by unfold heatAbs;omega)
      (heatStop_davis_exit ha hn he')).2
    rw [hs,Nat.cast_sub hv] at hu
    simp only [F,heatPay,heatDir,he,he.not_gt,ite_true,ite_false,heatAbs_symm v u,hs]
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hu)]
  have he : heatRow (n+1) (fun u v => F u v + F v u) ≤ 0 := by
    apply Finset.sum_nonpos
    intro u hu
    have hn : u+(n+1-u)=n+1 := by have := Finset.mem_range.mp hu;omega
    rcases le_total (n+1-u) u with h|h
    · exact hp _ _ hn h
    · dsimp only; rw [add_comm (F u (n+1-u))]; exact hp (n+1-u) u (by omega) h
  rw [heatRow_add, heatRow_reflect _ F] at he
  unfold F at he
  rw [heatRow_sub,heatRow_mul,heatRow_mul] at he
  unfold heatSharpResidual heatDisplacement heatPaid
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) h0]

end ThresholdHC.SharpConstants
end

/-!
# The work and second moment of the uncapped heat rule

The residual summed over exits has a limit fixed by calibration and
Wald's identity. We show that the sharp linear inequality at small drift
holds without a finite check. For arbitrary drift we reduce it to one
finite sum of residuals at a common cutoff.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

theorem heatSharpResidual_limit {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) :
    Tendsto (fun m => ∑ n ∈ Finset.range m, heatSharpResidual x n) atTop
      (𝓝 (x*(heatSecond x + (72/625)*heatWork x) - 12/25)) := by
  have ha : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have hw := (heatWork_hasSum ha h0.ne').tendsto_sum_nat
  have hv := (heatSecond_hasSum ha h0.ne').tendsto_sum_nat
  have hp := (heat_calibration ha h0.ne').tendsto_sum_nat
  rw [ite_eq_left h0] at hp
  have h := ((((hv.sub (hw.mul_const (11/125))).mul_const x).add
    ((heat_wald ha h0.ne').mul_const (72/625+11/125))).sub (hp.mul_const (24/25)))
  rw [show (heatSecond x - heatWork x * (11/125))*x +
    heatWork x*x*(72/625+11/125) - 1/2*(24/25) =
    x*(heatSecond x + (72/625)*heatWork x) - 12/25 by ring] at h
  simp only [heatSharpResidual,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul]
  exact h

theorem heatSharp_from_cutoff {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1)
    {N : ℕ} (ht : ∀ n ≥ N, heatSharpExit n)
    (he : ∑ n ∈ Finset.range N, heatSharpResidual x n ≤ 0) :
    x*(heatSecond x + (72/625)*heatWork x) ≤ 12/25 := by
  apply sub_nonpos.mp
  apply le_of_tendsto (heatSharpResidual_limit h0 hx)
  filter_upwards [eventually_ge_atTop N] with m hm
  refine le_trans (sub_nonpos.mp ?_) he
  rw [← Finset.sum_Ico_eq_sub _ hm]
  exact Finset.sum_nonpos fun n hn => heatSharpResidual_nonpos h0.le hx
    (ht n (Finset.mem_Ico.mp hn).1)

private theorem heatSharp_asymptotic_margin :
    davisAlpha*davisBeta/4 + (72/625)*(davisAlpha/davisBeta) < 23/50 := by
  have h₁ : davisAlpha*davisBeta ≤ 1.31*0.587 :=
    mul_le_mul (by linarith [davisAlpha_bounds.2]) heatSharp_beta.2 davisBeta_pos.le (by norm_num)
  have h₂ : davisAlpha/davisBeta ≤ 1.31/0.574 :=
    (div_le_div_of_nonneg_right (by linarith [davisAlpha_bounds.2] : davisAlpha ≤ 1.31)
      davisBeta_pos.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) heatSharp_beta.1)
  linarith

/-- The arithmetic-mean inequality holds for all sufficiently small
positive drifts. The cutoff is independent of the gap law. -/
theorem heatSharp_small_drift :
    ∀ᶠ x in 𝓝[>] (0:ℝ), x*(heatSecond x + (72/625)*heatWork x) < 23/50 := by
  obtain ⟨K,hK,hm⟩ := heat_moments
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hlog : Tendsto (fun x : ℝ => x*log (2/x)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (hx.mul_const (log 2)).sub (tendsto_log_mul_rpow_nhdsGT_zero
      (show (0:ℝ) < 1 by norm_num))
    rw [zero_mul,sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    rw [Real.log_div (by norm_num) hx.ne',Real.rpow_one]
    ring
  have he := (hlog.const_mul ((1+72/625)*K)).const_add
    (davisAlpha*davisBeta/4 + (72/625)*(davisAlpha/davisBeta))
  rw [mul_zero,add_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds heatSharp_asymptotic_margin),
    self_mem_nhdsWithin,hx.eventually (gt_mem_nhds zero_lt_one)] with x he h0 hx
  change 0 < x at h0
  obtain ⟨hw,hv⟩ := hm x h0 hx.le
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 h0.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 h0.le
  rw [mul_sub,show x*(davisAlpha/(davisBeta*x)) = davisAlpha/davisBeta by
    have := davisBeta_pos; field_simp] at h₁
  rw [mul_sub,show x*(davisAlpha*davisBeta/(4*x)) = davisAlpha*davisBeta/4 by
    field_simp] at h₂
  linarith

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- The natural-stop moments are integrable under every finite inverse
moment gap law. -/
theorem heatSharp_integrable (hI : Integrable (fun d : Gap => d.val⁻¹) μ) :
    Integrable (fun d : Gap => heatWork (2*d.val)) μ ∧
    Integrable (fun d : Gap => heatSecond (2*d.val)) μ := by
  obtain ⟨K,hK,h⟩ := heat_caps
  have h0 (d : Gap) : 0 < 2*d.val := mul_pos (by norm_num) d.property.1
  have hx (d : Gap) : 2*d.val ≤ 1 := by linarith [d.property.2]
  have ha (d : Gap) : |2*d.val| ≤ 1 := by rw [abs_of_pos (h0 d)]; exact hx d
  have hw (d : Gap) := heatCappedWork_tendsto (ha d) (h0 d).ne'
  have hv (d : Gap) := heatCappedSecond_tendsto (ha d) (h0 d).ne'
  have hm : Measurable (fun d : Gap => 2*d.val) := by fun_prop
  have hmw : Measurable (fun d : Gap => heatWork (2*d.val)) :=
    measurable_of_tendsto_metrizable (fun N => (continuous_heatCappedWork N).measurable.comp hm)
      (tendsto_pi_nhds.mpr hw)
  have hmv : Measurable (fun d : Gap => heatSecond (2*d.val)) :=
    measurable_of_tendsto_metrizable (fun N => (continuous_heatCappedSecond N).measurable.comp hm)
      (tendsto_pi_nhds.mpr hv)
  have he (d : Gap) (N : ℕ) :
      ‖heatCappedWork (2*d.val) N‖ ≤ (K/2)*d.val⁻¹ ∧
      ‖heatCappedSecond (2*d.val) N‖ ≤ (K/2)*d.val⁻¹ := by
    obtain ⟨⟨hw,hw'⟩,⟨hv,hv'⟩,_⟩ := h _ (h0 d) (hx d) N
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg hv]
    have hh : K * min (√(N:ℝ)) (1/(2*d.val)) ≤ K/2*d.val⁻¹ := by
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by ring)
    exact ⟨hw'.trans hh,hv'.trans hh⟩
  exact ⟨(hI.const_mul (K/2)).mono' hmw.aestronglyMeasurable
      (ae_of_all _ fun d => le_of_tendsto (hw d).norm (Eventually.of_forall fun N => (he d N).1)),
    (hI.const_mul (K/2)).mono' hmv.aestronglyMeasurable
      (ae_of_all _ fun d => le_of_tendsto (hv d).norm (Eventually.of_forall fun N => (he d N).2))⟩

omit [IsProbabilityMeasure μ] in
theorem heatSharp_product_of_bound
    (h : (∫ d : Gap, heatSecond (2*d.val) ∂μ) + (72/625)*(∫ d : Gap, heatWork (2*d.val) ∂μ)
      ≤ (6/25)*(∫ d : Gap, d.val⁻¹ ∂μ)) :
    (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
      (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  have hp' : 0 ≤ (∫ d : Gap, heatSecond (2*d.val) ∂μ) + (72/625)*(∫ d : Gap, heatWork (2*d.val) ∂μ) := by
    apply add_nonneg
    · exact integral_nonneg fun d => tsum_nonneg fun n =>
        (heatPaidSq_bounds (by rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) d.property.1)]
                               linarith [d.property.2]) n).1
    · refine mul_nonneg (by norm_num) (integral_nonneg fun d => tsum_nonneg fun n =>
        mul_nonneg (heatExitProb_nonneg ?_ n) (by positivity))
      rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) d.property.1)]
      linarith [d.property.2]
  nlinarith only [pow_le_pow_left₀ hp' h 2,
    sq_nonneg ((∫ d : Gap, heatSecond (2*d.val) ∂μ) - (72/625)*(∫ d : Gap, heatWork (2*d.val) ∂μ))]

omit [IsProbabilityMeasure μ] in
theorem heatSharp_product (hI : Integrable (fun d : Gap => d.val⁻¹) μ)
    (hp : ∀ᵐ d ∂μ, (2*d.val)*(heatSecond (2*d.val)+(72/625)*heatWork (2*d.val)) ≤ 12/25) :
    (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
      (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  obtain ⟨hw,hv⟩ := heatSharp_integrable μ hI
  have h : (∫ d : Gap, heatSecond (2*d.val) + (72/625)*heatWork (2*d.val) ∂μ) ≤
      ∫ d : Gap, (6/25)*d.val⁻¹ ∂μ := by
    refine integral_mono_ae (hv.add (hw.const_mul _)) (hI.const_mul _) ?_
    filter_upwards [hp] with d hd
    change heatSecond (2*d.val)+(72/625)*heatWork (2*d.val) ≤ 6/25*d.val⁻¹
    rw [←div_eq_mul_inv,le_div_iff₀ d.property.1]
    linarith
  rw [integral_add hv (hw.const_mul _),integral_const_mul,integral_const_mul] at h
  exact heatSharp_product_of_bound μ h

end ThresholdHC.SharpConstants
end

/-!
# Consequences of the heat work and variance comparison

The heat rule supplies a universal bound on the one-coin dual. A finite
residual check suffices for the stated numerical estimate. A large
inverse gap moment or sufficiently small drifts require no such check.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

theorem heatSharp_first (x : ℝ) : heatCappedSecond x 1 = 1/12 := by
  have he : heatMass 0 2 = 0 := max_eq_left (heatRaw_edge 0).le
  norm_num [heatCappedSecond,heatPaidSq,heatRow,Finset.sum_range_succ,heatPay,heatDir,
    heatAbs,heatStop,heatIncoming,heatLive,heatScore,heatReset,heatContinue,heatArrival,he]
  ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem oneCoinDual_le_heat_product (hI : Integrable (fun d : Gap => d.val⁻¹) μ) :
    oneCoinDual μ ≤ ENNReal.ofReal
      ((∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ)) := by
  obtain ⟨hw,hv⟩ := heatSharp_integrable μ hI
  have h0 (d : Gap) : 0 < 2*d.val := mul_pos (by norm_num) d.property.1
  have hx (d : Gap) : 2*d.val ≤ 1 := by linarith [d.property.2]
  have ha (d : Gap) : |2*d.val| ≤ 1 := by rw [abs_of_pos (h0 d)]; exact hx d
  have h₂ (N : ℕ) : (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ) ≤
      ∫ d : Gap, heatSecond (2*d.val) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun d => (heatCapped_bounds (ha d) N).1) hv ?_
    exact ae_of_all _ fun d => sub_nonneg.mp
      (heatCappedSecond_exp (N := N) (h0 d) (hx d) le_rfl (mul_nonneg (h0 d).le (sqrt_nonneg _))).1
  refine Truncated.dual_from_caps μ ?hp ?hw h₂
  case hw =>
    intro N
    refine integral_mono_of_nonneg (ae_of_all _ fun d =>
      (heatCapped_bounds (ha d) N).1.trans (heatCapped_bounds (ha d) N).2) hw ?_
    exact ae_of_all _ fun d => sub_nonneg.mp
      (heatCappedWork_exp (N := N) (h0 d) (hx d) le_rfl (mul_nonneg (h0 d).le (sqrt_nonneg _))).1
  case hp =>
    apply lt_of_lt_of_le _ (h₂ 1)
    simp_rw [heatSharp_first,integral_const,probReal_univ,one_smul]
    norm_num

/-- All gap laws share a single finite horizon for the residual test. -/
theorem heatSharp_finite_reduction :
    ∃ N : ℕ, ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      (∀ᵐ d ∂μ, ∑ n ∈ Finset.range N, heatSharpResidual (2*d.val) n ≤ 0) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp heatSharpExit_eventually
  refine ⟨N,fun ν hp hi h => ?_⟩
  let _ : IsProbabilityMeasure ν := hp
  apply heatSharp_product ν hi
  filter_upwards [h] with d hd
  exact heatSharp_from_cutoff (by linarith [d.property.1]) (by linarith [d.property.2]) hN hd

theorem heatSharp_small_support :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      (∀ᵐ d ∂μ, d.val ≤ r) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp heatSharp_small_drift
  refine ⟨r/2, half_pos hr, fun ν hp hi hs => ?_⟩
  let _ : IsProbabilityMeasure ν := hp
  apply heatSharp_product ν hi
  filter_upwards [hs] with d hd
  exact le_trans (h (show 2*d.val ∈ Set.Ioc 0 r from ⟨by linarith [d.property.1],by linarith⟩)).le (by norm_num)

end ThresholdHC.SharpConstants
end

/-!
# Uniform product bound near deterministic coins

On the deterministic coin the rule stops within three flips, paying
one-half. Strict slack there persists in a neighborhood, since the finite
sum up to the common cutoff is continuous and all later residuals are
nonpositive. This gives a support criterion allowing both ends at once.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

private theorem heat_row_one (n : ℕ) (F : ℕ → ℕ → ℝ) :
    heatRow (n+1) (fun u v => heatStop 1 n u v * F u v) =
      heatStop 1 n (n+1) 0 * F (n+1) 0 := by
  unfold heatRow
  rw [Finset.sum_eq_single_of_mem (n+1) (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self]
  intro i hi h
  have hn := Finset.mem_range.mp hi
  simp [heatStop,heatIncoming_eq 1 n i _ (by omega : i+(n+1-i)=n+1),heatLike,
    zero_pow (show n+1-i ≠ 0 by omega)]

private theorem heatSharpResidual_one_eq (n : ℕ) :
    heatSharpResidual 1 n = heatStop 1 n (n+1) 0 *
      (heatPay (n+1) (n+1) 0 ^ 2 + (n+1:ℝ)*(72/625) -
       heatPay (n+1) (n+1) 0 * (24/25)) := by
  have he : heatExitProb 1 n = heatStop 1 n (n+1) 0 := by
    simpa [heatExitProb] using heat_row_one n (fun _ _ => 1)
  rw [heatSharpResidual,heatPaidSq,heatPaid,heatDisplacement,he,heat_row_one,heat_row_one,
    heat_row_one]
  push_cast
  ring

private theorem heatSharpResidual_one_late (n : ℕ) (hn : 3 ≤ n) :
    heatSharpResidual 1 n = 0 := by
  have h : heatLive 1 n n 0 = 0 := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [heatLive_eq 1 _ _ _ (by rfl)]
      norm_num [heatAbs,heatMass,heatRaw,heatQ]
    | succ m hm ih =>
      simp [heatLive,heatIncoming,ih]
  rw [heatSharpResidual_one_eq]
  simp [heatStop,heatIncoming,h]

theorem heatSharpResidual_one (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Finset.range N, heatSharpResidual 1 n = -91/12500 := by
  rw [Finset.sum_range_add_sum_Ico _ hN |>.symm,
    Finset.sum_eq_zero (s := Finset.Ico 3 N) (fun n hn =>
      heatSharpResidual_one_late n (Finset.mem_Ico.mp hn).1),add_zero]
  have h₀ : heatMass 0 2 = 0 := heatMass_edge 0
  have h₁ : heatMass 1 3 = 0 := heatMass_edge 1
  have h₂ : heatMass 2 4 = 0 := heatMass_edge 2
  have h₃ : heatMass 3 3 = 0 := by norm_num [heatMass,heatRaw,heatQ]
  have h₄ : heatMass 2 2 = 1/15 := by norm_num [heatMass,heatRaw,heatQ]
  norm_num [Finset.sum_range_succ,heatSharpResidual_one_eq,heatPay,heatDir,heatAbs,heatStop,
    heatIncoming,heatLive,heatContinue,heatArrival,h₀,h₁,h₂,h₃,h₄,heatScore,heatReset]

theorem continuous_heatSharpResidual (n : ℕ) :
    Continuous (fun x => heatSharpResidual x n) := by
  have h (f : ℕ → ℕ → ℝ) :
      Continuous (fun x => heatRow (n+1) (fun u v => heatStop x n u v * f u v)) := by
    unfold heatRow
    refine continuous_finsetSum _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp_rw [heatStop,heatIncoming_eq _ n i _ (by omega : i+(n+1-i)=n+1),heatLike]
    fun_prop
  have he : Continuous (fun x => heatExitProb x n) := by
    simpa [heatExitProb] using h (fun _ _ => 1)
  exact ((((h (fun u v => heatPay (n+1) u v ^ 2)).sub
    ((he.mul continuous_const).mul continuous_const)).mul continuous_id).add
      ((h (fun u v => (u:ℝ)-v)).mul continuous_const)).sub
      ((h (fun u v => heatPay (n+1) u v)).mul continuous_const)

theorem heatSharp_near_one :
    ∀ᶠ x in 𝓝[≤] (1:ℝ), x*(heatSecond x + (72/625)*heatWork x) ≤ 12/25 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp heatSharpExit_eventually
  let m := max N 3
  have hh : Continuous (fun x => ∑ n ∈ Finset.range m, heatSharpResidual x n) :=
    continuous_finsetSum _ fun n _ => continuous_heatSharpResidual n
  have he : ∑ n ∈ Finset.range m, heatSharpResidual 1 n < 0 := by
    rw [heatSharpResidual_one _ (le_max_right _ _)]
    norm_num
  have ht := (hh.continuousWithinAt (x := (1:ℝ)) (s := Set.Iic 1)).eventually (gt_mem_nhds he)
  filter_upwards [ht,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with x h h₁ h₀
  exact heatSharp_from_cutoff h₀ h₁ (fun n hn => hN n ((le_max_left _ _).trans hn)) h.le

theorem heatSharp_two_ends :
    ∃ r : ℝ, 0 < r ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      (∀ᵐ d ∂μ, d.val ≤ r ∨ 1/2-r ≤ d.val) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp heatSharp_small_drift
  obtain ⟨s,hs,h'⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp heatSharp_near_one
  refine ⟨min (r/2) ((1-s)/2),lt_min (half_pos hr) (half_pos (sub_pos.mpr hs)),fun μ hp hI hd => ?_⟩
  let _ : IsProbabilityMeasure μ := hp
  apply heatSharp_product μ hI
  filter_upwards [hd] with d hd
  rcases hd with hd|hd
  · have hh := hd.trans (min_le_left _ _)
    exact le_trans (h (show 2*d.val ∈ Set.Ioc 0 r from
      ⟨by linarith [d.property.1],by linarith⟩)).le (by norm_num)
  · exact h' (show 2*d.val ∈ Set.Icc s 1 from ⟨by
      linarith [min_le_right (r/2) ((1-s)/2)],by linarith [d.property.2]⟩)

end ThresholdHC.SharpConstants
end

/-!
# The work product at large finite inverse moments

A uniform affine majorant preserves the strict margin in the small-drift
bound. This allows unrestricted support, including atoms at gap one-half.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

theorem heatSharp_affine :
    ∃ B : ℝ, 0 < B ∧ ∀ d : Gap, heatSecond (2*d.val) + (72/625)*heatWork (2*d.val) ≤
      (23/100)*d.val⁻¹ + B := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp heatSharp_small_drift
  change 0 < r at hr
  obtain ⟨K,hK,hs⟩ := heat_caps
  refine ⟨2*(K/r),by positivity,fun d => ?_⟩
  have hd := d.property.1
  have ht : 0 < 2*d.val := by positivity
  have hl : 2*d.val ≤ 1 := by linarith [d.property.2]
  rcases le_or_gt (2*d.val) r with hh|hh
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ hd]
    have he : (2*d.val)*(heatSecond (2*d.val) + (72/625)*heatWork (2*d.val)) < 23/50 :=
      h ⟨ht,hh⟩
    linarith
  have ha : |2*d.val| ≤ 1 := by rwa [abs_of_pos ht]
  have hlim := (heatCappedSecond_tendsto ha ht.ne').add
    ((heatCappedWork_tendsto ha ht.ne').const_mul (72/625))
  apply le_of_tendsto hlim
  filter_upwards [] with N
  obtain ⟨hw,hv,_⟩ := hs (2*d.val) ht hl N
  have hu : K * min (√(N:ℝ)) (1/(2*d.val)) ≤ K/r := by
    rw [div_eq_mul_one_div K r]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (one_div_le_one_div_of_le hr hh.le)) hK.le
  linarith only [hw.2.trans hu,hv.2.trans hu,div_pos hK hr,inv_pos.mpr hd]

theorem heatSharp_large_inverse :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      M ≤ (∫ d : Gap, d.val⁻¹ ∂μ) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 ∧
      oneCoinDual μ ≤ ENNReal.ofReal ((∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8) := by
  obtain ⟨B,hB,h⟩ := heatSharp_affine
  refine ⟨100*B,by positivity,fun μ hp hI hlarge => ?_⟩
  let _ : IsProbabilityMeasure μ := hp
  obtain ⟨hw,hv⟩ := heatSharp_integrable μ hI
  have hi : (∫ d : Gap, heatSecond (2*d.val) + (72/625)*heatWork (2*d.val) ∂μ) ≤
      ∫ d : Gap, (23/100)*d.val⁻¹ + B ∂μ :=
    integral_mono (hv.add (hw.const_mul _)) ((hI.const_mul _).add (integrable_const _)) h
  rw [integral_add hv (hw.const_mul _),integral_add (hI.const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hi
  have hprod := heatSharp_product_of_bound μ (by linarith only [hi,hlarge])
  exact ⟨hprod,(oneCoinDual_le_heat_product μ hI).trans (ENNReal.ofReal_le_ofReal hprod)⟩

end ThresholdHC.SharpConstants
end
