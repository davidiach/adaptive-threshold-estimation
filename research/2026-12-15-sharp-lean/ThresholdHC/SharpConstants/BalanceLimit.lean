import ThresholdHC.SharpConstants.BalanceEstimates
import ThresholdHC.SharpConstants.BalanceWalk
import ThresholdHC.SharpConstants.ClippedLower
import ThresholdHC.SharpConstants.CriticalPosterior
import ThresholdHC.SharpConstants.Integrated
import ThresholdHC.SharpConstants.Modulus

/-! Scale comparisons for the two real-budget caps. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap modulus clippedGap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem budget_modulus_pos {B : ℝ} (hB : 0 < B) : 0 < modulus μ (1/√B) := by
  have hh := cappedMoment_pos μ (Real.sqrt_pos.mpr hB)
  rw [cappedMoment_modulus μ (Real.sqrt_pos.mpr hB)] at hh
  exact pos_of_mul_pos_right hh (Real.sqrt_nonneg _)

theorem budget_modulus_zero : Tendsto (fun B => modulus μ (1/√B)) atTop (𝓝 0) := by
  have h0 : (0:ℝ) = ∫ _ : Gap, (0:ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : Gap => (1:ℝ))
    (F := fun B d => clippedGap (1/√B) d) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun B => Measurable.aestronglyMeasurable (by unfold clippedGap; fun_prop)
  · refine Eventually.of_forall fun B => Eventually.of_forall fun d => ?_
    have := d.property.1
    rw [Real.norm_eq_abs, clippedGap, abs_of_nonneg (by positivity)]
    exact min_le_left _ _
  · refine Eventually.of_forall fun d => ?_
    have h := (tendsto_const_nhds (x := (1:ℝ))).min
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop Real.tendsto_sqrt_atTop |>.div_const d.val)
    simpa [clippedGap] using h

theorem budget_scales
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    (N : ℝ → ℕ) (hn : ∀ᶠ B : ℝ in atTop, ⌊B⌋₊ ≤ 30*N B ∧ N B ≤ ⌊B⌋₊) :
    let s B := cappedMoment μ (√(N B))
    Tendsto (fun B => √(⌊B⌋₊:ℝ) * modulus μ (1/√B) / s B) atTop (𝓝 1) ∧
    Tendsto (fun B => s B ^ 2 / (⌊B⌋₊:ℝ)) atTop (𝓝 0) := by
  intro s
  have nf : ∀ᶠ B : ℝ in atTop, 0 < B ∧ 0 < ⌊B⌋₊ ∧ 0 < N B := by
    filter_upwards [hn,eventually_ge_atTop (2:ℝ)] with B h hB
    have := Nat.le_floor (n := 2) (by simpa using hB : ((2:ℕ):ℝ) ≤ B)
    exact ⟨by linarith, by omega, by omega⟩
  have he : Tendsto (fun B => s B / cappedMoment μ (√B)) atTop (𝓝 1) := by
    have hl := (cappedMoment_slow μ hpos hdyad (show (0:ℝ) < 1/8 by norm_num)).comp
      Real.tendsto_sqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · filter_upwards [nf,hn] with B hf h
      have hh : (⌊B⌋₊:ℝ) ≤ 30*(N B:ℝ) := by exact_mod_cast h.1
      have hp : (1:ℝ) ≤ N B := by exact_mod_cast hf.2.2
      have hg : (1:ℝ)/8 * √B ≤ √(N B) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow,Real.sq_sqrt hf.1.le]
        linarith [Nat.lt_floor_add_one B]
      apply div_le_div_of_nonneg_right _ (cappedMoment_nonneg μ (sqrt_nonneg _))
      exact integral_mono (cappedMoment_integrable μ (by positivity))
        (cappedMoment_integrable μ (sqrt_nonneg _)) (fun d => min_le_min hg le_rfl)
    · filter_upwards [nf,hn] with B hf h
      have hh := sqrt_le_sqrt ((Nat.cast_le.mpr h.2).trans (Nat.floor_le hf.1.le))
      refine (div_le_one (cappedMoment_pos μ (sqrt_pos.mpr hf.1))).2 ?_
      exact integral_mono (cappedMoment_integrable μ (sqrt_nonneg _))
        (cappedMoment_integrable μ (sqrt_nonneg _)) (fun d => min_le_min hh le_rfl)
  have ht := ((tendsto_nat_floor_div_atTop (R := ℝ)).sqrt).div he one_ne_zero
  rw [sqrt_one, div_one] at ht
  have hs : Tendsto (fun B => √(⌊B⌋₊:ℝ) * modulus μ (1/√B) / s B) atTop (𝓝 1) := by
    refine ht.congr' ?_
    filter_upwards [nf] with B hf
    rw [Pi.div_apply,sqrt_div (by positivity),cappedMoment_modulus μ (sqrt_pos.mpr hf.1)]
    have := budget_modulus_pos μ hf.1
    have := sqrt_pos.mpr hf.1
    have hp : 0 < s B := cappedMoment_pos μ (sqrt_pos.mpr (by exact_mod_cast hf.2.2))
    field_simp
  refine ⟨hs, ?_⟩
  have h := ((budget_modulus_zero μ).div hs one_ne_zero).pow 2
  rw [zero_div, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [nf] with B hf
  have := budget_modulus_pos μ hf.1
  have := hf.2.1
  have hp : 0 < s B := cappedMoment_pos μ (sqrt_pos.mpr (by exact_mod_cast hf.2.2))
  rw [Pi.div_apply,div_div_eq_mul_div, mul_comm, mul_div_mul_right _ _ (budget_modulus_pos μ hf.1).ne',
    div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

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

private theorem bal_signMean_range (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) : signMean μ q ∈ Icc (0:ℝ) 1 := by
  have hi := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
  exact ⟨integral_nonneg (fun d => (hq d).1),
    (integral_mono hi (integrable_const (1:ℝ)) (fun d => (hq d).2)).trans_eq (by simp)⟩

include hinf hpos hdyad in
theorem balance_call_limits {ι : Type*} {l : Filter ι} {B : ι → ℝ} (hB : Tendsto B l atTop)
    (q : ι → Gap → ℝ) (hm : ∀ i, Measurable (q i)) (hq : ∀ i d, q i d ∈ Icc (0:ℝ) 1) :
  let b := fun i => ⌊B i⌋₊
  let N := fun i => (b i+10) / 15
  let P := fun i => balCallLaw μ (q i) (N i)
  let s := fun i => cappedMoment μ (√(N i))
  Tendsto (fun i => (∫ x, heatCallCost (N i) x ∂P i) / s i) l (𝓝 1) ∧
  Tendsto (fun i => variance heatCallScore (P i) / s i) l (𝓝 (3/16)) ∧
  Tendsto (fun i => (∫ x, heatCallCost (N i) x ^ 2 ∂P i) / (b i * s i)) l (𝓝 0) ∧
  Tendsto (fun i => (∫ x, heatCallScore x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0) ∧
  Tendsto (fun i => b i * ((∫ x, heatCallScore x ∂P i) + 1/2 - signMean μ (q i)) ^ 2 / s i ^ 2)
    l (𝓝 0) := by
  intro b N P s
  have ht : Tendsto b l atTop := tendsto_nat_floor_atTop.comp hB
  have hn : Tendsto N l atTop := tendsto_atTop.2 fun k => by
    filter_upwards [ht.eventually (eventually_ge_atTop (15*k))] with i hi
    unfold N
    omega
  have hs : Tendsto s l atTop := (cappedMoment_diverges μ hinf).comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn))
  have hp (i) (hi : 0 < N i) : 0 < s i := cappedMoment_pos μ (by positivity)
  have hi : ∀ᶠ i in l, 0 < N i := hn.eventually (eventually_gt_atTop 0)
  have : ∀ i, IsProbabilityMeasure (P i) :=
    fun i => balCallLaw_probability μ (q i) (hm i) (hq i) (N i)
  have moments (i) (h : 0 < N i) := balCall_moments μ (q i) (hm i) (hq i) h
  obtain ⟨cw,cz⟩ := balance_integrated μ hinf hpos hdyad
  obtain ⟨cc,zz⟩ := balance_integrated_higher μ hinf hpos hdyad
  have hv : Tendsto (fun i => variance heatCallScore (P i) / s i) l
      (𝓝 (3/16)) := by
    have hmean : Tendsto (fun i => (∫ x, heatCallScore x ∂P i)^2 / s i) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := 1)).div_atTop hs) ?_ ?_
      · filter_upwards [hi] with i h
        exact div_nonneg (sq_nonneg _) (hp i h).le
      · filter_upwards [hi] with i h
        apply div_le_div_of_nonneg_right _ (hp i h).le
        unfold P
        rw [(moments i h).2.2.2.2.2.1]
        exact balance_mean_sq_bound μ _ (hm i) (hq i) _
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
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N i ≤ b i by unfold N; omega)) (hp i h).le
  have hbi := (balance_bias_limit μ hinf hpos hdyad hn q hm hq).pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hbi
  refine ⟨?_,hv,?_,?_,?_⟩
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
  · have hb := hbi.const_mul 30
    rw [mul_zero] at hb
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun i => by positivity) ?_
    filter_upwards [hi] with i h
    have hbn : (b i:ℝ) ≤ 30*(N i:ℝ) := by
      exact_mod_cast (show b i ≤ 30*N i by unfold N at *; omega)
    simp only [P, s, (moments i h).2.2.2.2.2.1, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbn (sq_nonneg _)) (sq_nonneg _)

include hinf hpos hdyad in
theorem balance_scaled_risk {ι : Type*} {l : Filter ι} {B : ι → ℝ} (hB : Tendsto B l atTop)
    (q : ι → Gap → ℝ) (hm : ∀ i, Measurable (q i)) (hq : ∀ i d, q i d ∈ Icc (0:ℝ) 1)
    {L : ℝ} (hL : 3/16 < L) :
    ∀ᶠ i in l, (⌊B i⌋₊:ℝ) * balanceRiskSq μ (q i) (B i) /
      cappedMoment μ (√((⌊B i⌋₊ + 10) / 15 : ℕ)) ^ 2 < L := by
  let b := fun i => ⌊B i⌋₊
  let N := fun i => (b i+10) / 15
  let P := fun i => balCallLaw μ (q i) (N i)
  let s := fun i => cappedMoment μ (√(N i))
  have ht : Tendsto b l atTop := tendsto_nat_floor_atTop.comp hB
  have hn : Tendsto N l atTop := tendsto_atTop.2 fun k => by
    filter_upwards [ht.eventually (eventually_ge_atTop (15*k))] with i hi
    unfold N
    omega
  have hi : ∀ᶠ i in l, 0 < N i := hn.eventually (eventually_gt_atTop 0)
  have : ∀ i, IsProbabilityMeasure (P i) :=
    fun i => balCallLaw_probability μ (q i) (hm i) (hq i) (N i)
  have moments (i) (h : 0 < N i) := balCall_moments μ (q i) (hm i) (hq i) h
  obtain ⟨hc,hv,hC,hZ,hbias⟩ := balance_call_limits μ hinf hpos hdyad hB q hm hq
  have hprod : (3:ℝ)/16 * 1 < L := by simpa using hL
  refine budget_triangular_mse P b (fun i => (N i:ℝ)) s (fun i => signMean μ (q i))
    (fun i => heatCallCost (N i)) (fun _ => heatCallScore) ?_ hc hv hC hZ hbias hprod
  · filter_upwards [hi, ht.eventually (eventually_gt_atTop 50)] with i h hb
    exact ⟨by omega, by exact_mod_cast (show 4*N i ≤ b i by unfold N; omega), cappedMoment_pos μ (by positivity),
      bal_signMean_range μ _ (hm i) (hq i), fun x => (heatCallCost_bounds h x).1,
      fun x => (heatCallCost_bounds h x).2, measurable_heatCallCost _, measurable_heatCallScore,
      (moments i h).2.1, (moments i h).2.2.1⟩

include hinf hpos hdyad in
/-- Uniform in the sign law at each real budget, including the floor operations. -/
theorem balance_risk_upper {L : ℝ} (hL : 3/16 < L) :
    ∀ᶠ B : ℝ in atTop, ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) →
      balanceRiskSq μ q B ≤ L * modulus μ (1 / √B)^2 := by
  obtain ⟨R,hR,hr⟩ := exists_between hL
  have hr0 : 0 < R := lt_of_le_of_lt (by norm_num) hR
  let Q := {q : Gap → ℝ // Measurable q ∧ ∀ d, q d ∈ Icc (0:ℝ) 1}
  have ht : Tendsto (@Prod.fst ℝ Q) (comap Prod.fst atTop) atTop := tendsto_comap
  have he := balance_scaled_risk μ hinf hpos hdyad ht (fun i => i.2.val)
    (fun i => i.2.property.1) (fun i => i.2.property.2) hR
  obtain ⟨S,hS,hsub⟩ := mem_comap.mp he
  have hlim : Tendsto (fun B : ℝ => R + R / (⌊B⌋₊:ℝ)) atTop (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := R)).div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))).const_add R
  filter_upwards [hS, eventually_gt_atTop (51:ℝ), hlim.eventually (Iio_mem_nhds hr)]
    with B hs hB hh
  intro q hm hq
  have hx : (⌊B⌋₊:ℝ) * balanceRiskSq μ q B / cappedMoment μ (√((⌊B⌋₊+10)/15:ℕ)) ^ 2 < R :=
    hsub (show (B,(⟨q,hm,hq⟩ : Q)) ∈ Prod.fst ⁻¹' S from hs)
  have h8 : 51 ≤ ⌊B⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hb : 0 < (⌊B⌋₊ : ℝ) := by exact_mod_cast (show 0 < ⌊B⌋₊ by omega)
  have hn : 0 < ((⌊B⌋₊+10)/15 : ℕ) := by omega
  have hp : 0 < B := by linarith
  have hu : √((⌊B⌋₊+10)/15:ℕ) ≤ √B := Real.sqrt_le_sqrt
    ((Nat.cast_le.mpr ((show (⌊B⌋₊+10)/15 ≤ ⌊B⌋₊ by omega))).trans (Nat.floor_le hp.le))
  have hsqrt : 0 < √((⌊B⌋₊+10)/15:ℕ) := by positivity
  have hmom := cappedMoment_pos μ hsqrt
  have hle : cappedMoment μ (√((⌊B⌋₊+10)/15:ℕ)) ≤ cappedMoment μ (√B) :=
    sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hu) (gapCDF_nonneg μ _)).trans
      (cappedMoment_incr μ hsqrt hu).1)
  have hconv : R * B ≤ L * (⌊B⌋₊:ℝ) := by
    change R + R / (⌊B⌋₊:ℝ) < L at hh
    have hh' := mul_lt_mul_of_pos_right hh hb
    rw [add_mul, div_mul_cancel₀ _ hb.ne'] at hh'
    nlinarith [Nat.lt_floor_add_one B]
  apply le_of_mul_le_mul_left _ hb
  calc
    _ ≤ R * cappedMoment μ (√((⌊B⌋₊+10)/15:ℕ))^2 :=
      ((div_lt_iff₀ (by positivity)).mp hx).le
    _ ≤ R * cappedMoment μ (√B)^2 := by gcongr
    _ = R * B * modulus μ (1 / √B)^2 := by
      rw [cappedMoment_modulus μ (Real.sqrt_pos.mpr hp), mul_pow, Real.sq_sqrt hp.le, mul_assoc]
    _ ≤ L * (⌊B⌋₊:ℝ) * modulus μ (1 / √B)^2 := by gcongr
    _ = _ := by ring

end ThresholdHC.SharpConstants
end

/-!
# Comparing two worst-case risks at equal error

For balance we test the clipped average on the conditionally fair sign
law. The lower estimate is for that average itself, with the random
number of completed calls. The upper estimate is uniform over sign laws.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean modulus)

def balanceWorst (μ : Measure Gap) (B : ℝ) : ℝ :=
  √(sSup {R | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Icc (0:ℝ) 1) ∧ balanceRiskSq μ q B = R})

theorem balance_cap_fraction :
    ∀ᶠ B : ℝ in atTop, ⌊B⌋₊ ≤ 30*((⌊B⌋₊+10)/15) ∧ (⌊B⌋₊+10)/15 ≤ ⌊B⌋₊ := by
  filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (51:ℕ))] with B hB
  omega

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinf hpos hdyad in
theorem balance_risk_lower {L : ℝ} (hL : L < 3/16) :
    ∀ᶠ B : ℝ in atTop, L * modulus μ (1/√B)^2 < balanceRiskSq μ (fun _ => 1/2) B := by
  let b := fun B : ℝ => ⌊B⌋₊
  let N := fun B => (b B + 10) / 15
  let s := fun B => cappedMoment μ (√(N B))
  let q := fun _ : Gap => (1:ℝ)/2
  have hm : Measurable q := measurable_const
  have hq : ∀ d, q d ∈ Icc (0:ℝ) 1 := fun _ => ⟨by norm_num [q],by norm_num [q]⟩
  let P := fun B => balCallLaw μ q (N B)
  have : ∀ B, IsProbabilityMeasure (P B) := fun B => balCallLaw_probability μ q hm hq _
  obtain ⟨hc,hv,hC,hZ,_⟩ := balance_call_limits μ hinf hpos hdyad
    (B := fun B : ℝ => B) tendsto_id (fun _ => q) (fun _ => hm) (fun _ => hq)
  obtain ⟨hω,hs⟩ := budget_scales μ hpos hdyad N balance_cap_fraction
  obtain ⟨R,hR,hr⟩ := exists_between hL
  have ht : ∀ᶠ B in atTop, 0 < b B ∧ 0 < N B := by
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (51:ℕ))] with B hb
    unfold N b
    omega
  have hlow := budget_triangular_lower P b s (fun B => heatCallCost (N B)) (fun _ => heatCallScore)
    (by
      filter_upwards [ht] with B hB
      have hn := hB.2
      have hx := balCall_moments μ q hm hq hn
      refine ⟨hB.1,cappedMoment_pos μ (by positivity),fun x => (heatCallCost_bounds hn x).1,
        measurable_heatCallCost _,measurable_heatCallScore,balCallLaw_integrable μ q (N B) _,
        hx.2.1,hx.2.2.1,?_⟩
      unfold P
      rw [hx.2.2.2.2.2.1]
      simp [q]) one_pos hc hv hC hZ hs (L := R) (by rwa [mul_one])
  have hc' := (hω.pow 2).const_mul L
  rw [one_pow,mul_one] at hc'
  filter_upwards [ht,hlow,hc'.eventually (gt_mem_nhds hR)] with B hb hrisk hscale
  have hh : signMean μ q = 1/2 := by simp [signMean,q]
  have h' : R < b B * balanceRiskSq μ q B / s B ^ 2 := by
    unfold balanceRiskSq
    rw [hh]
    exact hrisk
  have hp : 0 < (b B:ℝ) := by exact_mod_cast hb.1
  have hn := hb.2
  have hs' : 0 < s B := cappedMoment_pos μ (by positivity)
  have he : L * (√(b B:ℝ) * modulus μ (1/√B) / s B)^2 < b B * balanceRiskSq μ q B / s B ^ 2 :=
    lt_trans hscale h'
  rw [div_pow,mul_pow,Real.sq_sqrt hp.le,← mul_div_assoc, mul_left_comm] at he
  exact lt_of_mul_lt_mul_left ((div_lt_div_iff_of_pos_right (sq_pos_of_pos hs')).mp he) hp.le

include hinf hpos hdyad in
theorem balance_limit :
    Tendsto (fun B => balanceWorst μ B / modulus μ (1/√B)) atTop (𝓝 (√3/4)) := by
  let S := fun B => {R | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Icc (0:ℝ) 1) ∧
    balanceRiskSq μ q B = R}
  have hm (B) : balanceRiskSq μ (fun _ => 1/2) B ∈ S B :=
    ⟨_,measurable_const,fun _ => ⟨by norm_num,by norm_num⟩,rfl⟩
  have upper (x : ℝ) (hx : 3/16 < x) :
      ∀ᶠ B : ℝ in atTop, ∀ r ∈ S B, r ≤ x * modulus μ (1/√B)^2 := by
    filter_upwards [balance_risk_upper μ hinf hpos hdyad hx] with B hb
    rintro r ⟨q,hq,hq',rfl⟩
    exact hb q hq hq'
  have hs : Tendsto (fun B => sSup (S B) / modulus μ (1/√B)^2) atTop (𝓝 (3/16)) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [balance_risk_lower μ hinf hpos hdyad ha,upper 1 (by norm_num),
        eventually_gt_atTop (0:ℝ)] with B hl hu hp
      exact (lt_div_iff₀ (sq_pos_of_pos (budget_modulus_pos μ hp))).2
        (hl.trans_le (le_csSup ⟨_,hu⟩ (hm B)))
    · intro a ha
      obtain ⟨b,hb,hb'⟩ := exists_between ha
      filter_upwards [upper b hb,eventually_gt_atTop (0:ℝ)] with B hu hp
      exact lt_of_le_of_lt ((div_le_iff₀ (sq_pos_of_pos (budget_modulus_pos μ hp))).2
        (csSup_le ⟨_,hm B⟩ hu)) hb'
  have hr := hs.sqrt
  rw [sqrt_div (by norm_num), show √(16:ℝ) = 4 by norm_num] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hp
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (budget_modulus_pos μ hp).le]
  rfl

include hinf hpos in
theorem heat_balance_equal_error
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun B => heatWorst μ (davisAlpha^2/3 * B) / balanceWorst μ B) atTop (𝓝 1) := by
  have hd := hreg 2 (by norm_num)
  have hh := (critical_limits μ hinf hpos hreg).2.2.2
  have hb := balance_limit μ hinf hpos hd
  have := davisAlpha_pos
  have he := equal_error_of_limits μ hpos hd _ _ (by positivity) (by positivity) hh hb
  rwa [div_div_div_cancel_right₀ (by norm_num : (4:ℝ) ≠ 0), div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at he

end ThresholdHC.SharpConstants
end
