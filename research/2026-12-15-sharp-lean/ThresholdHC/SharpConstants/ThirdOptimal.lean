import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ThresholdHC.SharpConstants.HeatWalk
import ThresholdHC.SharpConstants.ThirdScore

/-!
# The cost of omitting ties

At a tie the squared likelihood carries a central binomial factor.
The square-root bound for the heat reset controls this factor, leaving
a logarithmic series after summing over the possible durations.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Finset

def thirdTie (x : ℝ) (n : ℕ) :=
  thirdRow x (n+1) (fun s => if s=0 then (25:ℝ) else 0)

private theorem third_tie_weight {x : ℝ} (hx : |x| ≤ 1) (n k : ℕ) (h : 2*k=n) :
    balLive x n k ≤ (1-x^2/2)^n/(n+1:ℝ) := by
  have hx' : x^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg x) hx (n:=2)
  have he : balLive x n k =
      (((n.choose k:ℝ)/2^n)^2)*(1-x^2)^k := by
    rw [balLive,show n-k=k by omega, mul_assoc _ (((1+x)/2)^k),← mul_pow,
      show (1+x)/2*((1-x)/2) = (1-x^2)/(2^2) by ring,div_pow,← pow_mul, h,inv_pow]
    ring
  have hs := pow_le_pow_left₀ (heatReset_bounds n).1 (heatReset_bounds n).2 2
  rw [sq_sqrt (by positivity),heatReset,ite_eq_left (show n%2=0 by omega),
    show n/2=k by omega] at hs
  have hb : ((n.choose k:ℝ)/2^n)^2 ≤ 1/(n+1:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(n+1:ℝ)^2 by positivity)
    rw [← mul_pow,← mul_div_assoc]
    exact hs.trans_eq (by field_simp)
  have hp : (1-x^2)^k ≤ (1-x^2/2)^n := by
    rw [← h,pow_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx') (by nlinarith [sq_nonneg (x^2)]) _
  rw [he]
  conv_rhs => rw [div_eq_inv_mul]
  exact mul_le_mul (by simpa only [one_div] using hb) hp
    (pow_nonneg (sub_nonneg.mpr hx') k) (by positivity)

private theorem thirdTie_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    thirdTie x n ≤ 25*((1-x^2/2)^(n+1)/(n+1:ℝ)) := by
  have hx' : x^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg x) hx (n:=2)
  have hn : 0 ≤ 1-x^2/2 := by linarith
  have he (k : ℕ) : balS (n+1) k = 0 ↔ 2*k = n+1 := by
    rw [balS,sub_eq_zero]
    exact_mod_cast Iff.rfl
  simp only [thirdTie,thirdRow,he]
  by_cases h : ∃ k, 2*k=n+1
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega)) (fun j _ hj => by
      rw [ite_eq_right (show 2*j ≠ n+1 by omega),mul_zero]),ite_eq_left hk,mul_comm]
    refine mul_le_mul_of_nonneg_left ((third_tie_weight hx _ _ hk).trans ?_) (by norm_num)
    rw [Nat.cast_add,Nat.cast_one]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · rw [sum_eq_zero (fun k _ => by rw [ite_eq_right (fun hk => h ⟨k,hk⟩),mul_zero])]
    positivity

theorem thirdTie_partial {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) (N : ℕ) :
    (∑ n ∈ range N, thirdTie x n) ≤ 25 * -log (x^2/2) := by
  have hx' : x^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg x) hx (n:=2)
  have hn : 0 ≤ 1-x^2/2 := by linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (show |1-x^2/2| < 1 by
    rw [abs_of_nonneg hn]; linarith [sq_pos_of_ne_zero h0])
  rw [sub_sub_cancel] at hs
  refine (sum_le_sum (s := range N) fun n _ => thirdTie_le hx n).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((hs.summable.sum_le_tsum (range N)
    (fun n _ => by positivity)).trans_eq hs.tsum_eq) (by norm_num)

end ThresholdHC.SharpConstants
end

/-!
# Pointwise lower bound for the third score

Subtracting twice the correction s²/(n+1) absorbs the cubic remainder:
the remaining quadratic coefficient is positive throughout 0 ≤ t ≤ n.
The cost of deleting a tie is bounded by 25.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

def thirdLowerF (n s : ℝ) := thirdF n s - 2*s^2/(n+1)

set_option maxHeartbeats 800000 in
private theorem third_lower_exact {n : ℝ} (hn : 0 < n) (s : ℝ) :
    let t := s^2/n
    (thirdP n s)^2 + thirdLowerF n s - thirdPred n s (thirdLowerF (n-1)) =
      -16 + 256*(s^2/n) - 102*(s^2/n^2) + 18/n + 11/n^2 +
      t*(58*n^3+6*n^2-51*n+7)/(n^3*(n+1)) +
      t^2*(2*n*(n+1)^2 - n*(2*n+1)*t + 3*n^2+52*n+42)/(n^2*(n+1)^2) := by
  simp only [thirdP, thirdLowerF, thirdF, thirdPred, sub_add_cancel]
  field_simp
  ring

private theorem third_tie_lower {n : ℝ} (hn : 1 ≤ n) (s : ℝ) :
    (thirdP n s)^2 - (if s=0 then (25:ℝ) else 0) ≤ s^2/n^2*(1600*(thirdZ n s)^2) := by
  have hp : 0 < n := by linarith
  by_cases hs : s = 0
  · have hh := div_le_self (by norm_num : (0:ℝ) ≤ 1) hn
    simp [hs,thirdP]
    rw [one_div] at hh
    nlinarith [inv_pos.mpr hp]
  rw [ite_eq_right hs, sub_zero, thirdZ]
  exact le_of_eq (by field_simp; ring)

theorem third_second_ge {n : ℝ} (hn : 1 ≤ n) (s : ℝ) (hs : |s| ≤ n) :
    -16 + 256*(s^2/n) - 102*(s^2/n^2) - (if s=0 then (25:ℝ) else 0) ≤
      s^2/n^2*(1600*(thirdZ n s)^2) + thirdLowerF n s -
        thirdPred n s (thirdLowerF (n-1)) := by
  have hp : 0 < n := by linarith
  let t := s^2/n
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ n := by
    unfold t
    rw [div_le_iff₀ hp, ← sq, ← sq_abs s]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have ha : 0 ≤ 58*n^3+6*n^2-51*n+7 := by
    have h₃ : n^1 ≤ n^3 := pow_le_pow_right₀ hn (by decide)
    nlinarith
  have hb : 0 ≤ 2*n*(n+1)^2 - n*(2*n+1)*t + 3*n^2+52*n+42 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ n*(2*n+1) by positivity),
      sq_nonneg n, hp]
  have h₁ : 0 ≤ t*(58*n^3+6*n^2-51*n+7)/(n^3*(n+1)) := by positivity
  have h₂ : 0 ≤ t^2*(2*n*(n+1)^2 - n*(2*n+1)*t + 3*n^2+52*n+42)/(n^2*(n+1)^2) := by positivity
  have he := third_lower_exact hp s
  dsimp only at he
  unfold t at h₁ h₂
  linarith only [he,third_tie_lower hn s,h₁,h₂,show 0 ≤ 18/n by positivity,
    show 0 ≤ 11/n^2 by positivity]

end ThresholdHC.SharpConstants
end

/-!
# Matching lower bound for the third-score second moment

We retain the loss at ties explicitly. The polynomial terms telescope
against the modified even correction, and its final value is bounded
above by the original correction.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Finset Filter
open scoped Topology

variable {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0)

include hx

private theorem thirdSq_lower_step (n : ℕ) :
    -16*balG x (n+1) + 256*thirdWork x n - 102*thirdOut x n (fun _ => 1) - thirdTie x n ≤
      1600*thirdSq x n + thirdRow x (n+1) (thirdLowerF (n+1:ℝ)) -
      thirdRow x n (thirdLowerF n) := by
  rw [← thirdRow_pred x n (thirdLowerF n)]
  simp only [thirdSq,thirdWork,thirdOut,thirdTie,thirdRow,balG,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ n+1 := by have := mem_range.mp hk; omega
  have hi := third_second_ge (show 1 ≤ (n:ℝ)+1 by simp) (balS (n+1) k)
    (by simpa using balS_abs_le _ _ hk')
  rw [add_sub_cancel_right] at hi
  have hw : balStop x n k * (n+1:ℝ) =
      balLive x (n+1) k * (balS (n+1) k ^ 2 / (n+1:ℝ)) := by
    unfold balStop
    field_simp
  rw [hw]
  simp only [balStop]
  linear_combination mul_le_mul_of_nonneg_left hi (balLive_nonneg hx (n+1) k)

private theorem thirdSq_lower_partial (N : ℕ) :
    240*(∑ n ∈ range N, balG x n) - 256*N*balG x N - 86 + 86*balG x N -
      (∑ n ∈ range N, thirdTie x n) ≤
    1600*(∑ n ∈ range N, thirdSq x n) + thirdRow x N (thirdLowerF N) := by
  induction N with
  | zero => norm_num [thirdLowerF,thirdF]
  | succ n ih =>
    have h := thirdSq_lower_step hx n
    rw [thirdWork_eq,thirdOut_mass] at h
    simp only [sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [h,ih]

private theorem thirdLowerF_le (N : ℕ) :
    thirdRow x N (thirdLowerF N) ≤ thirdRow x N (thirdF N) := by
  unfold thirdRow
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (balLive_nonneg hx _ _)
  exact sub_le_self _ (by positivity)

include h0 in
theorem thirdSq_lower :
    240*(2/|x|) - 86 + 25*log (x^2/2) ≤ 1600*(∑' n, thirdSq x n) := by
  have h₁ := ((((thirdG_hasSum hx h0).tendsto_sum_nat.const_mul 240).sub
    ((thirdG_limit hx h0).const_mul 256)).sub_const 86).add_const (25*log (x^2/2))
  have h₂ := ((thirdSq_summable hx h0).hasSum.tendsto_sum_nat.const_mul 1600).add
    (thirdRowF_limit hx h0)
  rw [mul_zero,sub_zero] at h₁
  rw [add_zero] at h₂
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [] with n
  linarith only [thirdSq_lower_partial hx n,thirdTie_partial hx h0 n,
    thirdLowerF_le hx n,balG_nonneg hx n]

end ThresholdHC.SharpConstants
end

/-!
# Sharpness of the third score

Use a population with one gap and independent fair signs. Its variance
is exactly the average of the two conditional second moments. The two
bounds squeeze gap times variance to 3/20 as the gap decreases to zero.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

def thirdFairVariance (d : Gap) :=
  variance (fun a : ℝ × ℝ => 1/2+a.2) (thirdLaw (Measure.dirac d) (fun _ => 1/2))

theorem thirdFairVariance_eq (d : Gap) :
    thirdFairVariance d = 1/2 * (∑' n, thirdSq (2*d.val) n) +
      (1-1/2) * (∑' n, thirdSq (-(2*d.val)) n) := by
  let μ := Measure.dirac d
  let q : Gap → ℝ := fun _ => 1/2
  have hm : Measurable q := measurable_const
  have hq : ∀ a, q a ∈ Set.Icc (0:ℝ) 1 := by intro a; norm_num [q]
  have hI : Integrable (fun a : Gap => (a:ℝ)⁻¹) μ := integrable_dirac (by simp)
  let _ := thirdLaw_probability μ hm hq
  have hz := (thirdLaw_second μ hm hq hI).1
  have hc : (∫ a, a.2 ∂thirdLaw μ q) = 0 := by
    rw [thirdLaw_mean μ hm hq hI,signMean]
    simp [q]
  change variance (fun a => 1/2+a.2) (thirdLaw μ q) = _
  rw [variance_const_add hz.aestronglyMeasurable,variance_eq_sub hz,hc,zero_pow (by decide : (2:ℕ)≠0),
    sub_zero]
  have hi := (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz
  have he := thirdLaw_integral μ hm hq (fun a => a.2^2) hi
  simp only [μ,q,integral_dirac] at he
  obtain ⟨hp,hn⟩ := thirdGap_sign d
  obtain ⟨h₁,h₂,_⟩ := thirdGap d hp
  obtain ⟨h₃,h₄,_⟩ := thirdGap d hn
  exact he.unique (((thirdSq_summable h₁ h₂).hasSum.mul_left (1/2)).add
    ((thirdSq_summable h₃ h₄).hasSum.mul_left (1-1/2)))

theorem thirdFairVariance_sandwich (d : Gap) :
    3/20 + (25*((d:ℝ)*log 2 + 2*(log d.val*d.val))-86*d.val)/1600 ≤
      d.val * thirdFairVariance d ∧ d.val * thirdFairVariance d ≤ 3/20 := by
  let μ := Measure.dirac d
  let q : Gap → ℝ := fun _ => 1/2
  have hm : Measurable q := measurable_const
  have hq : ∀ a, q a ∈ Set.Icc (0:ℝ) 1 := by intro a; norm_num [q]
  have hI : Integrable (fun a : Gap => (a:ℝ)⁻¹) μ := integrable_dirac (by simp)
  have he : inspectMoment μ = (d:ℝ)⁻¹ := by simp [inspectMoment,μ]
  have hd := d.property.1
  constructor
  · rw [thirdFairVariance_eq]
    obtain ⟨hp,hn⟩ := thirdGap_sign d
    obtain ⟨h₁,h₂,e₁⟩ := thirdGap d hp
    obtain ⟨h₃,h₄,e₂⟩ := thirdGap d hn
    have hpos := thirdSq_lower h₁ h₂
    have hneg := thirdSq_lower h₃ h₄
    have hz : log ((2*d.val)^2/2) = log 2 + 2*log d.val := by
      rw [show (2*d.val)^2/2 = 2*d.val^2 by ring,Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      norm_num
    rw [e₁,hz] at hpos
    rw [e₂,neg_sq,hz] at hneg
    linarith only [mul_le_mul_of_nonneg_left hpos hd.le,mul_le_mul_of_nonneg_left hneg hd.le,
      mul_inv_cancel₀ hd.ne']
  · have h := (third_score μ hm hq hI).2.2.2.2.2
    rw [he] at h
    exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq (by field_simp)

/-- Limits along any family of positive gaps tending to zero. -/
theorem third_score_sharp {ι : Type*} {l : Filter ι} {d : ι → Gap}
    (hd : Tendsto (fun i => (d i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (d i:ℝ) * thirdFairVariance (d i)) l (𝓝 (3/20)) := by
  have hd' : Tendsto (fun i => (d i:ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd,Eventually.of_forall fun i => (d i).property.1⟩
  have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hd'
  simp only [Real.rpow_one] at h
  have ht := (((((hd.mul_const (log 2)).add (h.const_mul 2)).const_mul 25).sub
    (hd.const_mul 86)).div_const 1600).const_add (3/20)
  simp only [mul_zero,zero_mul,sub_zero,zero_div,add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun i => (thirdFairVariance_sandwich (d i)).1)
    (fun i => (thirdFairVariance_sandwich (d i)).2)

/-- Even the family of single-gap fair-sign laws requires coefficient 3/20. -/
theorem third_score_best {C : ℝ} (h : ∀ d : Gap, thirdFairVariance d ≤ C * (d:ℝ)⁻¹) :
    3/20 ≤ C := by
  let d : ℕ → Gap := fun n => ⟨1/((n:ℝ)+2),by
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith⟩
  have hd : Tendsto (fun i => (d i:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply le_of_tendsto (third_score_sharp hd)
  filter_upwards [] with i
  have hp := (d i).property.1
  exact (mul_le_mul_of_nonneg_left (h _) hp.le).trans_eq (by field_simp)

end ThresholdHC.SharpConstants
end
