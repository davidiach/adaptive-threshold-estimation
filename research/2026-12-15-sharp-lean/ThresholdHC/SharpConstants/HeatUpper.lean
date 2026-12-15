import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.CallMoments
import ThresholdHC.SharpConstants.CompletedAverages
import ThresholdHC.SharpConstants.Integrated
import ThresholdHC.SharpConstants.UniformLower

/-! Squared risk of the completed and clipped heat average at a real budget. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap signMean)

def heatRiskSq (μ : Measure Gap) (q : Gap → ℝ) (B : ℝ) : ℝ :=
  let b := ⌊B⌋₊
  let N := b / 4
  let K := completedCount (heatCallCost N) b
  let avg := fun ω => (∑ j ∈ range (K ω), heatCallScore (ω j)) / (K ω : ℝ)
  ∫ ω, (max 0 (min 1 (avg ω + 1/2)) - signMean μ q) ^ 2
    ∂Measure.infinitePi (fun _ : ℕ => heatCallLaw μ q N)

end ThresholdHC.SharpConstants
end

/-!
# Sharp upper bound for the clipped completed average

The sign kernel may change with the budget. The observable implementation
of the one-call law is a separate question from this distributional result.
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

private theorem signMean_range (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) : signMean μ q ∈ Icc (0:ℝ) 1 := by
  have hi := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
  exact ⟨integral_nonneg (fun d => (hq d).1),
    (integral_mono hi (integrable_const (1:ℝ)) (fun d => (hq d).2)).trans_eq (by simp)⟩

private theorem heat_mean_sq_bound (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) (n : ℕ) :
    (∫ d : Gap, (2*q d-1) * heatCappedMean (2*d.val) n ∂μ)^2 ≤ (2+4*exp 55)^2 := by
  have he : (∫ d : Gap, exp (-((2*d.val*√n)^2)/8) ∂μ) ≤ 1 := by
    have hh (d : Gap) : exp (-((2*d.val*√n)^2)/8) ≤ 1 :=
      exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    have hi : Integrable (fun d : Gap => exp (-((2*d.val*√n)^2)/8)) μ :=
      (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun d => by rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; exact hh d)
    exact (integral_mono hi (integrable_const _) hh).trans_eq (by simp)
  have hh := abs_le.mp ((heat_bias_bound μ q hm hq n).trans
    (mul_le_of_le_one_right (by positivity) he))
  have hs := signMean_range μ q hm hq
  apply sq_le_sq.mpr
  rw [abs_of_pos (by positivity : 0 < 2+4*exp 55), abs_le]
  constructor <;> linarith [hs.1,hs.2]

include hinf hpos hdyad in
private theorem heat_scaled_risk {ι : Type*} {l : Filter ι} {B : ι → ℝ} (hB : Tendsto B l atTop)
    (q : ι → Gap → ℝ) (hm : ∀ i, Measurable (q i)) (hq : ∀ i d, q i d ∈ Icc (0:ℝ) 1)
    {L : ℝ} (hL : (davisAlpha/4)^2 < L) :
    ∀ᶠ i in l, (⌊B i⌋₊:ℝ) * heatRiskSq μ (q i) (B i) /
      cappedMoment μ (√(⌊B i⌋₊ / 4 : ℕ)) ^ 2 < L := by
  let b := fun i => ⌊B i⌋₊
  let N := fun i => b i / 4
  let P := fun i => heatCallLaw μ (q i) (N i)
  let s := fun i => cappedMoment μ (√(N i))
  have ht : Tendsto b l atTop := tendsto_nat_floor_atTop.comp hB
  have hn : Tendsto N l atTop := tendsto_atTop.2 fun k => by
    filter_upwards [ht.eventually (eventually_ge_atTop (4*k))] with i hi
    unfold N
    omega
  have hs : Tendsto s l atTop := (cappedMoment_diverges μ hinf).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hp (i) (hi : 0 < N i) : 0 < s i := cappedMoment_pos μ (by positivity)
  have hi : ∀ᶠ i in l, 0 < N i := hn.eventually (eventually_gt_atTop 0)
  have : ∀ i, IsProbabilityMeasure (P i) :=
    fun i => heatCallLaw_probability μ (q i) (hm i) (hq i) (N i)
  have moments (i) (h : 0 < N i) := heatCall_moments μ (q i) (hm i) (hq i) h
  obtain ⟨cw,cz⟩ := heat_integrated μ hinf hpos hdyad
  obtain ⟨cc,zz⟩ := heat_integrated_higher μ hinf hpos hdyad
  have hv : Tendsto (fun i => variance heatCallScore (P i) / s i) l
      (𝓝 (davisAlpha*davisBeta/4/2)) := by
    have hmean : Tendsto (fun i => (∫ x, heatCallScore x ∂P i)^2 / s i) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (2+4*exp 55)^2)).div_atTop hs) ?_ ?_
      · filter_upwards [hi] with i h
        exact div_nonneg (sq_nonneg _) (hp i h).le
      · filter_upwards [hi] with i h
        apply div_le_div_of_nonneg_right _ (hp i h).le
        unfold P
        rw [(moments i h).2.2.2.2.2.1]
        exact heat_mean_sq_bound μ _ (hm i) (hq i) _
    have hh := (cz.comp hn).sub hmean
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hi] with i h
    rw [variance_eq_sub (moments i h).2.1, sub_div]
    simp only [Function.comp_apply, s, P, Pi.pow_apply, (moments i h).2.2.2.2.2.2.1]
  have lift0 (G : ι → ℝ) (hg : ∀ i, 0 ≤ G i)
      (hl : Tendsto (fun i => G i / ((N i:ℝ) * s i)) l (𝓝 0)) :
      Tendsto (fun i => G i / ((b i:ℝ) * s i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
    · filter_upwards [hi] with i h
      exact div_nonneg (hg i) (mul_nonneg (by positivity) (hp i h).le)
    · filter_upwards [hi] with i h
      refine div_le_div_of_nonneg_left (hg i) (mul_pos (by positivity) (hp i h)) ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self (b i) 4) (hp i h).le
  have hbi := (heat_bias_limit μ hinf hpos hdyad hn q hm hq).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hbi
  have hprod : davisAlpha*davisBeta/4/2 * (davisAlpha/davisBeta/2) < L := by
    have := davisBeta_pos
    convert hL using 1
    field_simp
    ring
  refine budget_triangular_mse P b (fun i => (N i:ℝ)) s (fun i => signMean μ (q i))
    (fun i => heatCallCost (N i)) (fun _ => heatCallScore) ?_ ?_ hv ?_ ?_ ?_ hprod
  · filter_upwards [hi, ht.eventually (eventually_gt_atTop 0)] with i h hb
    exact ⟨hb, by exact_mod_cast (show 4*N i ≤ b i by unfold N; omega), hp i h,
      signMean_range μ _ (hm i) (hq i), fun x => (heatCallCost_bounds h x).1,
      fun x => (heatCallCost_bounds h x).2, measurable_heatCallCost _, measurable_heatCallScore,
      (moments i h).2.1, (moments i h).2.2.1⟩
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
  · have hb := hbi.const_mul 8
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun i => by positivity) ?_
    filter_upwards [hi] with i h
    have hbn : (b i:ℝ) ≤ 8*(N i:ℝ) := by
      exact_mod_cast (show b i ≤ 8*N i by unfold N at *; omega)
    simp only [P, s, (moments i h).2.2.2.2.2.1, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbn (sq_nonneg _)) (sq_nonneg _)

include hinf hpos hdyad in
/-- Uniform in the sign law at each real budget, including the floor operations. -/
theorem heat_risk_upper {L : ℝ} (hL : (davisAlpha/4)^2 < L) :
    ∀ᶠ B : ℝ in atTop, ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) →
      heatRiskSq μ q B ≤ L * modulus μ (1 / √B)^2 := by
  obtain ⟨R,hR,hr⟩ := exists_between hL
  have hr0 : 0 < R := lt_of_le_of_lt (sq_nonneg _) hR
  let Q := {q : Gap → ℝ // Measurable q ∧ ∀ d, q d ∈ Icc (0:ℝ) 1}
  have ht : Tendsto (@Prod.fst ℝ Q) (comap Prod.fst atTop) atTop := tendsto_comap
  have he := heat_scaled_risk μ hinf hpos hdyad ht (fun i => i.2.val)
    (fun i => i.2.property.1) (fun i => i.2.property.2) hR
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp he
  have hlim : Tendsto (fun B : ℝ => R + R / (⌊B⌋₊:ℝ)) atTop (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := R)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))).const_add R
  filter_upwards [hS, eventually_gt_atTop (8:ℝ), hlim.eventually (Iio_mem_nhds hr)]
    with B hs hB hh
  intro q hm hq
  have hx : (⌊B⌋₊:ℝ) * heatRiskSq μ q B / cappedMoment μ (√(⌊B⌋₊/4:ℕ)) ^ 2 < R :=
    hsub (show (B,(⟨q,hm,hq⟩ : Q)) ∈ Prod.fst ⁻¹' S from hs)
  have h8 : 8 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hb : 0 < (⌊B⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊B⌋₊ by omega)
  have hn : 0 < (⌊B⌋₊/4 : ℕ) := by omega
  have hp : 0 < B := by linarith
  have hu : √(⌊B⌋₊/4:ℕ) ≤ √B := Real.sqrt_le_sqrt
    ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (Nat.floor_le hp.le))
  have hsqrt : 0 < √(⌊B⌋₊/4:ℕ) := by positivity
  have hmom := cappedMoment_pos μ hsqrt
  have hle : cappedMoment μ (√(⌊B⌋₊/4:ℕ)) ≤ cappedMoment μ (√B) :=
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hu) (gapCDF_nonneg μ _)).trans
      (cappedMoment_incr μ hsqrt hu).1)
  have hconv : R * B ≤ L * (⌊B⌋₊:ℝ) := by
    change R + R / (⌊B⌋₊:ℝ) < L at hh
    have hh' := mul_lt_mul_of_pos_right hh hb
    rw [add_mul, div_mul_cancel₀ _ hb.ne'] at hh'
    nlinarith [Nat.lt_floor_add_one B]
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ R * cappedMoment μ (√(⌊B⌋₊/4:ℕ))^2 :=
      ((div_lt_iff₀ (by positivity)).mp hx).le
    _ ≤ R * cappedMoment μ (√B)^2 := by gcongr
    _ = R * B * modulus μ (1 / √B)^2 := by
      rw [cappedMoment_modulus μ (Real.sqrt_pos.mpr hp), mul_pow, Real.sq_sqrt hp.le, mul_assoc]
    _ ≤ L * (⌊B⌋₊:ℝ) * modulus μ (1 / √B)^2 := by gcongr
    _ = _ := by ring

end ThresholdHC.SharpConstants
end

/-!
# From a uniform bound on the clipped risk to matching minimax limits

Separate the two model-specific inputs, the posterior envelope for the
lower bound and the observable finite-tree implementation for the upper.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap modulus)

def heatWorst (μ : Measure Gap) (B : ℝ) : ℝ :=
  √(sSup {R | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Icc (0:ℝ) 1) ∧ heatRiskSq μ q B = R})

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

private theorem modulus_pos_budget {B : ℝ} (hB : 0 < B) :
    0 < modulus μ (1 / √B) := by
  have hh := cappedMoment_pos μ (Real.sqrt_pos.mpr hB)
  rw [cappedMoment_modulus μ (Real.sqrt_pos.mpr hB)] at hh
  exact pos_of_mul_pos_right hh (Real.sqrt_nonneg _)

theorem critical_limits_of_bounds
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    (hpost : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
        |wordPosterior μ (bandDirection r τ) n k| ≤ (1/davisAlpha+ε)*√n)
    (hreal : ∀ {B R : ℝ}, 4 ≤ B → 0 ≤ R →
      (∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) → heatRiskSq μ q B ≤ R) →
        R ∈ hardTreeRiskSet μ B) :
    Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => prefixMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) := by
  have ha := davisAlpha_pos
  have hl := critical_lower_of_posterior μ hinf hpos hdyad ha hpost (finiteTreeMinimax μ)
    ((eventually_ge_atTop (1:ℝ)).mono fun _ hb => finiteTreeMinimax_approximable μ hb)
  have lower (x : ℝ) (hx : x < davisAlpha / 4) :
      ∀ᶠ B : ℝ in atTop, x < finiteTreeMinimax μ B / modulus μ (1/√B) := by
    have hh := lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity :
      0 < davisAlpha / 4)).2 hx) hl
    filter_upwards [eventually_lt_of_lt_liminf hh] with B hB
    exact lt_of_not_ge (fun he => (not_le_of_gt hB) (ENNReal.ofReal_le_ofReal he))
  have upper (x : ℝ) (hx : davisAlpha / 4 < x) :
      ∀ᶠ B : ℝ in atTop, finiteTreeMinimax μ B / modulus μ (1/√B) ≤
        hardTreeMinimax μ B / modulus μ (1/√B) ∧
        hardTreeMinimax μ B / modulus μ (1/√B) ≤ heatWorst μ B / modulus μ (1/√B) ∧
        heatWorst μ B / modulus μ (1/√B) < x := by
    obtain ⟨y,h₁,h₂⟩ := exists_between hx
    have hy : 0 < y := lt_trans (by positivity) h₁
    have hlim := heat_risk_upper μ hinf hpos hdyad (L := y^2) (by nlinarith)
    filter_upwards [hlim, eventually_ge_atTop (4:ℝ)] with B hB h4
    have hp := modulus_pos_budget μ (by linarith : 0 < B)
    let S := {R | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Icc (0:ℝ) 1) ∧ heatRiskSq μ q B = R}
    have hu : ∀ r ∈ S, r ≤ y^2 * modulus μ (1/√B)^2 := by
      rintro r ⟨q,hm,hq,rfl⟩
      exact hB q hm hq
    have hn : S.Nonempty := ⟨_, fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hr : 0 ≤ sSup S := by
      obtain ⟨_,q,hm,hq,rfl⟩ := hn
      have hh : 0 ≤ heatRiskSq μ q B := integral_nonneg (fun _ => sq_nonneg _)
      exact hh.trans (le_csSup ⟨_,hu⟩ ⟨q,hm,hq,rfl⟩)
    have ht := hreal h4 hr (fun q hm hq => le_csSup ⟨_,hu⟩ ⟨q,hm,hq,rfl⟩)
    refine ⟨div_le_div_of_nonneg_right (finiteTreeMinimax_le_hardTreeMinimax μ (by linarith)) hp.le,
      div_le_div_of_nonneg_right (Real.le_sqrt (Real.sqrt_nonneg _) hr |>.2
        (hardTreeMinimax_sq_le μ ht)) hp.le, lt_of_le_of_lt ?_ h₂⟩
    rw [div_le_iff₀ hp]
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow]; exact csSup_le hn hu⟩)
  have hs := upper (davisAlpha/4+1) (by linarith)
  have hfin : Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) :=
    tendsto_order.2 ⟨lower,fun x hx => (upper x hx).mono fun _ h => lt_of_le_of_lt
      (h.1.trans h.2.1) h.2.2⟩
  refine ⟨hfin, hfin.congr' ?_, tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩,
    tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
    rw [prefixMinimax_eq_finiteTreeMinimax μ hB]
  · filter_upwards [lower x hx,hs] with B h h'
    exact h.trans_le h'.1
  · exact (upper x hx).mono fun _ h => lt_of_le_of_lt h.2.1 h.2.2
  · filter_upwards [lower x hx,hs] with B h h'
    exact h.trans_le (h'.1.trans h'.2.1)
  · exact (upper x hx).mono fun _ h => h.2.2

end ThresholdHC.SharpConstants
end
