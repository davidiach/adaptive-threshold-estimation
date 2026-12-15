import Mathlib.MeasureTheory.Function.L2Space
import ThresholdHC.SharpConstants.HeatMoments
import ThresholdHC.SharpConstants.Integrated

/-!
# The joint law of one capped heat call

Natural exits are indexed by the last transition and its head count.
All live mass at the cap forms one additional atom, with cost N and zero
score. We integrate the two conditional drift laws against the given sign
kernel before forming a probability measure on the common space ℝ × ℝ.
The coordinates need not be independent.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)

/-- The extra atom `none` is the event of reaching the cap still active. -/
abbrev HeatCallIndex (N : ℕ) := Option ((n : Fin N) × Fin (n.val+2))

def heatCallPoint (N : ℕ) : HeatCallIndex N → ℝ × ℝ
  | none => (N,0)
  | some ⟨n,u⟩ => ((n.val:ℝ)+1, heatPay (n.val+1) u.val (n.val+1-u.val))

def heatCallWeight (N : ℕ) (x : ℝ) : HeatCallIndex N → ℝ
  | none => heatRow N (heatLive x N)
  | some ⟨n,u⟩ => heatStop x n.val u.val (n.val+1-u.val)

/-- The cap is enforced on the entire outcome space, including null points. -/
def heatCallCost (N : ℕ) (a : ℝ × ℝ) := max 1 (min (N:ℝ) a.1)

def heatCallScore (a : ℝ × ℝ) := a.2

@[fun_prop] theorem measurable_heatCallCost (N : ℕ) : Measurable (heatCallCost N) := by
  unfold heatCallCost
  fun_prop

@[fun_prop] theorem measurable_heatCallScore : Measurable heatCallScore := measurable_snd

theorem heatCallCost_bounds {N : ℕ} (hN : 0 < N) (a : ℝ × ℝ) :
    heatCallCost N a ∈ Icc (1:ℝ) N :=
  ⟨le_max_left _ _,max_le (by exact_mod_cast hN) (min_le_left _ _)⟩

/-- Summing over the finite atom index exposes the stopping rows and
the single forced-cap atom. -/
theorem heatCallWeight_sum (N : ℕ) (x : ℝ) (g : ℝ × ℝ → ℝ) :
    (∑ i, heatCallWeight N x i * g (heatCallPoint N i)) =
    (∑ n ∈ range N, heatRow (n+1)
      (fun u v => heatStop x n u v * g ((n:ℝ)+1,heatPay (n+1) u v))) +
      heatRow N (heatLive x N)*g (N,0) := by
  rw [Fintype.sum_option, Fintype.sum_sigma, add_comm, Finset.sum_range]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [heatRow,Finset.sum_range]
  rfl

theorem heatCallWeight_total (N : ℕ) (x : ℝ) : ∑ i, heatCallWeight N x i = 1 := by
  have he := heatCallWeight_sum N x (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans (heat_stop_finite x N)

theorem heatCallWeight_range (N : ℕ) {x : ℝ} (hx : |x| ≤ 1) (i : HeatCallIndex N) :
    heatCallWeight N x i ∈ Icc (0:ℝ) 1 := by
  have hn (j : HeatCallIndex N) : 0 ≤ heatCallWeight N x j := by
    rcases j with _ | ⟨n,u⟩
    · exact heatSurvival_nonneg hx N
    · exact heatStop_nonneg hx n.val u.val (n.val+1-u.val) (by omega)
  exact ⟨hn i,(single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq
    (heatCallWeight_total N x)⟩

@[fun_prop] theorem continuous_heatCallWeight (N : ℕ) (i : HeatCallIndex N) :
    Continuous (fun x => heatCallWeight N x i) := by
  rcases i with _ | ⟨n,u⟩
  · simp only [heatCallWeight,heatRow]
    refine continuous_finsetSum _ fun j hj => ?_
    simp only [Finset.mem_range] at hj
    simp_rw [heatLive_eq _ _ _ _ (show j+(N-j)=N by omega), heatLike]
    fun_prop
  · simp only [heatCallWeight,heatStop]
    simp_rw [heatIncoming_eq _ _ _ _ (show u.val+(n.val+1-u.val)=n.val+1 by omega),heatLike]
    fun_prop

/-- Conditional weight of an indexed atom given the gap. -/
def heatCallMix (q : Gap → ℝ) (N : ℕ) (i : HeatCallIndex N) (d : Gap) : ℝ :=
  q d*heatCallWeight N (2*d.val) i + (1-q d)*heatCallWeight N (-(2*d.val)) i

/-- Joint probability law of cost and score for one capped heat call. -/
def heatCallLaw (μ : Measure Gap) (q : Gap → ℝ) (N : ℕ) : Measure (ℝ × ℝ) :=
  ∑ i : HeatCallIndex N, ENNReal.ofReal (∫ d, heatCallMix q N i d ∂μ) •
    Measure.dirac (heatCallPoint N i)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Icc (0:ℝ) 1)

include hq in
theorem heatCallMix_range (N : ℕ) (i : HeatCallIndex N) (d : Gap) :
    heatCallMix q N i d ∈ Icc (0:ℝ) 1 := by
  have hd : |2*d.val| ≤ 1 := by rw [abs_le]; constructor <;> linarith [d.property.1,d.property.2]
  have hp := heatCallWeight_range N hd i
  have hn := heatCallWeight_range N (show |-(2*d.val)| ≤ 1 by rw [abs_neg]; exact hd) i
  have hv := hq d
  have h₀ := sub_nonneg.mpr hv.2
  exact ⟨add_nonneg (mul_nonneg hv.1 hp.1) (mul_nonneg h₀ hn.1),
    (add_le_add (mul_le_of_le_one_right hv.1 hp.2)
      (mul_le_of_le_one_right h₀ hn.2)).trans_eq (by ring)⟩

omit [IsProbabilityMeasure μ] in
theorem heatCallLaw_integrable (N : ℕ) (g : ℝ × ℝ → ℝ) :
    Integrable g (heatCallLaw μ q N) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include hm hq

/-- Expectation of an arbitrary real function on the finite support.
No regularity of the sign kernel beyond measurability is required. -/
theorem heatCallLaw_expectation (N : ℕ) (g : ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    (hF : ∀ x, (∑ i, heatCallWeight N x i * g (heatCallPoint N i)) = F x) :
    (∫ a, g a ∂heatCallLaw μ q N) =
      ∫ d, q d * F (2*d.val) + (1-q d)*F (-(2*d.val)) ∂μ := by
  have hi (i : HeatCallIndex N) : Integrable (heatCallMix q N i) μ := by
    apply Integrable.of_mem_Icc 0 1 _ (ae_of_all _ (heatCallMix_range q hq N i))
    have hc := (continuous_heatCallWeight N i).measurable
    exact ((hm.mul (hc.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val)))).add
      ((measurable_const.sub hm).mul
        (hc.comp (by fun_prop : Measurable (fun d : Gap => -(2*d.val)))))).aemeasurable
  have hw (i : HeatCallIndex N) : 0 ≤ ∫ d, heatCallMix q N i d ∂μ :=
    integral_nonneg fun d => (heatCallMix_range q hq N i d).1
  have hx := integrable_finsetSum_measure.mp (heatCallLaw_integrable μ q N g)
  unfold heatCallLaw
  rw [integral_finsetSum_measure hx]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (hw _)]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const (g (heatCallPoint N i)))]
  apply integral_congr_ae
  filter_upwards [] with d
  simp only [heatCallMix,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hF]

theorem heatCallLaw_probability (N : ℕ) : IsProbabilityMeasure (heatCallLaw μ q N) := by
  have he := heatCallLaw_expectation μ q hm hq N (fun _ => 1) (fun _ => 1)
    (fun x => by simp only [mul_one,heatCallWeight_total])
  simp only [mul_one,add_sub_cancel,
    integral_const,probReal_univ,smul_eq_mul] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

/-- For an even conditional expectation the entire dependence on the
sign kernel cancels under mixing. -/
theorem heatCallLaw_even (N : ℕ) (g : ℝ × ℝ → ℝ) (F : ℝ → ℝ)
    (hF : ∀ x, (∑ i, heatCallWeight N x i * g (heatCallPoint N i)) = F x)
    (he : ∀ x, F (-x) = F x) :
    (∫ a, g a ∂heatCallLaw μ q N) = ∫ d : Gap, F (2*d.val) ∂μ := by
  rw [heatCallLaw_expectation μ q hm hq N g F hF]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only
  rw [he]
  ring

omit [IsProbabilityMeasure μ] hm hq in
private theorem heat_cost_row {N : ℕ} (hN : 0 < N) (x : ℝ) (g : ℝ → ℝ) :
    (∑ i, heatCallWeight N x i * g (heatCallCost N (heatCallPoint N i))) =
      (∑ n ∈ range N, heatExitProb x n*g ((n:ℝ)+1)) + heatRow N (heatLive x N)*g N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [heatCallWeight_sum N x (fun a => g (heatCallCost N a))]
  have e (k : ℝ) (h : 1 ≤ k) (h' : k ≤ N) (y : ℝ) : heatCallCost N (k,y) = k := by
    simp only [heatCallCost,min_eq_right h',max_eq_right h]
  rw [e N hn le_rfl]
  congr 1
  refine sum_congr rfl fun n h => ?_
  have h₀ : (1:ℝ) ≤ n+1 := by simp
  have h₁ : (n:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp h
  simp only [e _ h₀ h₁, heatRow_mul, heatExitProb]

omit [IsProbabilityMeasure μ] hm hq in
private theorem heat_score_row (N : ℕ) (x : ℝ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    (∑ i, heatCallWeight N x i * g (heatCallScore (heatCallPoint N i))) =
    ∑ n ∈ range N, heatRow (n+1)
      (fun u v => heatStop x n u v * g (heatPay (n+1) u v)) := by
  rw [heatCallWeight_sum N x (fun a => g (heatCallScore a))]
  simp only [heatCallScore,hg,mul_zero,add_zero]

/-- Joint law and the five moment identities needed by the shared-budget
analysis. Only the first score moment depends on the sign kernel. -/
theorem heatCall_moments {N : ℕ} (hN : 0 < N) :
    let P := heatCallLaw μ q N
    IsProbabilityMeasure P ∧ MemLp heatCallScore 2 P ∧
    Integrable (fun x => heatCallScore x ^ 4) P ∧
    (∫ x, heatCallCost N x ∂P) = (∫ d : Gap, heatCappedWork (2*d.val) N ∂μ) ∧
    (∫ x, heatCallCost N x ^ 2 ∂P) = (∫ d : Gap, heatCappedWorkSq (2*d.val) N ∂μ) ∧
    (∫ x, heatCallScore x ∂P) = (∫ d : Gap, (2*q d-1)*heatCappedMean (2*d.val) N ∂μ) ∧
    (∫ x, heatCallScore x ^ 2 ∂P) = (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ) ∧
    (∫ x, heatCallScore x ^ 4 ∂P) = (∫ d : Gap, heatCappedFourth (2*d.val) N ∂μ) := by
  intro P
  refine ⟨heatCallLaw_probability μ q hm hq N,?_,heatCallLaw_integrable μ q N _,?_,?_,?_,?_,?_⟩
  · exact (memLp_two_iff_integrable_sq measurable_heatCallScore.aestronglyMeasurable).mpr
      (heatCallLaw_integrable μ q N _)
  · exact heatCallLaw_even μ q hm hq N _ (fun x => heatCappedWork x N)
      (fun x => (heat_cost_row hN x id).trans (heatCappedWork_eq x N).symm)
      (fun x => heatCappedWork_neg x N)
  · exact heatCallLaw_even μ q hm hq N _ (fun x => heatCappedWorkSq x N)
      (fun x => heat_cost_row hN x (fun t => t^2)) (fun x => heatCappedWorkSq_neg x N)
  · have H := heatCallLaw_expectation μ q hm hq N heatCallScore (fun x => heatCappedMean x N)
      (fun x => heat_score_row N x id rfl)
    apply H.trans
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    dsimp only
    rw [heatCappedMean_neg]
    ring
  · exact heatCallLaw_even μ q hm hq N _ (fun x => heatCappedSecond x N)
      (fun x => heat_score_row N x (fun t => t^2) (by norm_num)) (fun x => heatCappedSecond_neg x N)
  · exact heatCallLaw_even μ q hm hq N _ (fun x => heatCappedFourth x N)
      (fun x => heat_score_row N x (fun t => t^4) (by norm_num)) (fun x => heatCappedFourth_neg x N)

end ThresholdHC.SharpConstants
end

/-!
# Bias over all sign kernels

The exponential envelope can itself be viewed as an integrated profile
with limiting coefficient zero. This avoids separate tail summation.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

private lemma exp_square_bound (x : ℝ) :
    x * exp (-(x^2)/8) ≤ 8 ∧ x^2 * exp (-(x^2)/8) ≤ 8 := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have he := Real.add_one_le_exp (x^2/8)
  constructor <;> nlinarith [sq_nonneg (x-1)]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinf hpos hdyad in
theorem integrated_exp :
    Tendsto (fun n : ℕ => √n * (∫ d : Gap, exp (-((2*d.val * √n)^2)/8) ∂μ) /
      cappedMoment μ (√n)) atTop (𝓝 0) := by
  let F (n : ℕ) (d : Gap) := √n * exp (-((2*d.val * √n)^2)/8)
  have he (n : ℕ) (d : Gap) := exp_square_bound (2*d.val*√n)
  have h : Tendsto (fun n : ℕ => (∫ d, F n d ∂μ) / cappedMoment μ (√n))
      atTop (𝓝 ((0:ℝ)/2)) := by
    refine integrate_profile μ hinf hpos hdyad (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop) (K := 8) F (fun _ => by unfold F; fun_prop) ?_ ?_
    · intro n d
      have hd := d.property.1
      unfold F
      refine ⟨by positivity, ?_⟩
      change _ ≤ 8 * min (√n) (1/(2*d.val))
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
      refine le_min ?_ ?_
      · have hb := Real.exp_le_one_iff.mpr (show -((2*d.val * √n)^2)/8 ≤ 0 by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
        nlinarith [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (n:ℝ)), Real.sqrt_nonneg (n:ℝ)]
      · rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : 0 < 2*d.val)]
        linarith only [(he n d).1]
    · intro ε hε
      refine ⟨max 2 (8/ε), 1, le_max_left _ _, one_pos, fun n d hM _ => ?_⟩
      have hd := d.property.1
      let x : ℝ := 2*d.val*√n
      have hx : 0 < x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) ((le_max_left _ _).trans hM)
      have hh := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hM)
      rw [sub_zero, abs_of_nonneg (by unfold F; positivity)]
      change _ ≤ ε
      unfold F
      apply le_of_mul_le_mul_left _ hx
      unfold x
      simp only [Function.comp_apply] at hh
      linarith only [(he n d).2,hh]
  simpa only [F,integral_const_mul,zero_div] using h

theorem heat_bias_bound (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) (n : ℕ) :
    let m := ∫ d : Gap, (2*q d-1) * heatCappedMean (2*d.val) n ∂μ
    |m + 1/2 - signMean μ q| ≤
      (1+4*exp 55) * ∫ d : Gap, exp (-((2*d.val*√n)^2)/8) ∂μ := by
  let F (d : Gap) := (2*q d-1) * heatCappedMean (2*d.val) n
  let G (d : Gap) := exp (-((2*d.val*√n)^2)/8)
  let K := 1+4*exp 55
  have hp : 0 < K := by unfold K; positivity
  have hg (d : Gap) : G d ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
  have hi : Integrable G μ :=
    (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by unfold G; fun_prop))
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs, abs_of_pos (by unfold G; positivity)]; exact hg d)
  have hq' := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
  have hb (d : Gap) : |F d + 1/2 - q d| ≤ K * G d := by
    have hc : |2*q d-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [(hq d).1,(hq d).2])
    rw [show F d + 1/2 - q d = (2*q d-1)*(heatCappedMean (2*d.val) n-1/2) by unfold F; ring,
      abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans
      (heatCappedMean_bias (by linarith [d.property.1]) (by linarith [d.property.2]) n)
  have hf : Integrable F μ := by
    refine (integrable_const (K+1)).mono' (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun d => ?_)
    · exact ((measurable_const.mul hm).sub measurable_const).mul
        ((continuous_heatCappedMean n).measurable.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val)))
    · rw [Real.norm_eq_abs, abs_le]
      have h := abs_le.mp ((hb d).trans (mul_le_of_le_one_right hp.le (hg d)))
      constructor <;> linarith [(hq d).1,(hq d).2]
  have h := norm_integral_le_of_norm_le (hi.const_mul K) (f := fun d => F d + 1/2 - q d)
    (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hb d)
  rw [Real.norm_eq_abs, integral_sub (show Integrable (fun d => F d + 1/2) μ from hf.add (integrable_const _)) hq',
    integral_add hf (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul] at h
  exact h

include hinf hpos hdyad in
theorem heat_bias_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ} (ht : Tendsto N l atTop)
    (q : ι → Gap → ℝ) (hm : ∀ i, Measurable (q i)) (hq : ∀ i d, q i d ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => √(N i) * ((∫ d : Gap, (2*q i d-1) * heatCappedMean (2*d.val) (N i) ∂μ)
      + 1/2 - signMean μ (q i)) / cappedMoment μ (√(N i))) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hh := ((integrated_exp μ hinf hpos hdyad).comp ht).const_mul (1+4*exp 55)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℕ))] with i hn
  have hp := cappedMoment_pos μ (by positivity : 0 < √(N i))
  simp only [Function.comp_apply]
  rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hp, ← mul_div_assoc,
    mul_left_comm (1+4*exp 55)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (heat_bias_bound μ (q i) (hm i) (hq i) (N i)) (Real.sqrt_nonneg _)) hp.le

end ThresholdHC.SharpConstants
end
