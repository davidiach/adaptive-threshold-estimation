import ThresholdHC.SharpConstants.BalanceWalk
import ThresholdHC.SharpConstants.Integrated

/-!
# Error profiles for the balance walk

A nonnegative profile bounded both by a multiple of the square root
of the cap and by the reciprocal of that scale times the inverse drift
squared contributes a lower order term. This covers the terminal row
and the Gaussian envelope for the bias.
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
theorem balance_error_profile (F : ℕ → ℝ → ℝ) (hc : ∀ n, Continuous (F n))
    (hf : ∀ n : ℕ, ∀ x : ℝ, 0 < x → x ≤ 1 →
      0 ≤ F n x ∧ F n x ≤ 16 * √n ∧ x^2 * √n * F n x ≤ 16) :
    Tendsto (fun n : ℕ => (∫ d : Gap, F n (2*d.val) ∂μ) / cappedMoment μ (√n))
      atTop (𝓝 0) := by
  have hh (n : ℕ) (d : Gap) := hf n (2*d.val) (by linarith [d.property.1])
    (by linarith [d.property.2])
  conv_rhs => rw [← zero_div (2:ℝ)]
  refine integrate_profile μ hinf hpos hdyad (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop) (K := 16) (fun n d => F n (2*d.val))
    (fun n => (hc n).measurable.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val))) ?_ ?_
  · intro n d
    obtain ⟨hl,hu,ht⟩ := hh n d
    have hx : 0 < 2*d.val := by linarith [d.property.1]
    refine ⟨hl, ?_⟩
    change _ ≤ 16 * min (√n) (1 / (2*d.val))
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    refine le_min hu ?_
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hx]
    rcases le_total (2*d.val * √n) 1 with h | h
    · linarith only [mul_le_mul_of_nonneg_right hu hx.le, h]
    · linarith only [ht, mul_le_mul_of_nonneg_right h (mul_nonneg hx.le hl)]
  · intro ε hε
    refine ⟨max 2 (16/ε), 1, le_max_left _ _, one_pos, fun n d hM _ => ?_⟩
    have hx : 0 < 2*d.val := by linarith [d.property.1]
    have hm : 16/ε ≤ 2*d.val * √n := (le_max_right _ _).trans hM
    have hp : 0 < 2*d.val * √n := lt_of_lt_of_le (by positivity) hm
    rw [sub_zero, abs_of_nonneg (mul_nonneg hx.le (hh n d).1)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [(hh n d).2.2, (div_le_iff₀ hε).mp hm]

private theorem balance_kernel_bounds {x : ℝ} (n : ℕ) :
    √n * exp (-((x * √n)^2)/16) ≤ 16 * √n ∧
    x^2 * √n * (√n * exp (-((x * √n)^2)/16)) ≤ 16 := by
  constructor
  · have hh := Real.exp_le_one_iff.mpr (show -((x*√n)^2)/16 ≤ 0 by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (n:ℝ)),
      Real.sqrt_nonneg (n:ℝ)]
  · rw [← mul_assoc, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp ((x*√n)^2/16)]

include hinf hpos hdyad in
theorem balance_exp_limit :
    Tendsto (fun n : ℕ => √n * (∫ d : Gap, exp (-((2*d.val * √n)^2)/16) ∂μ) /
      cappedMoment μ (√n)) atTop (𝓝 0) := by
  have h := balance_error_profile μ hinf hpos hdyad
    (fun n x => √n * exp (-((x * √n)^2)/16)) (by intro n; fun_prop)
    (fun n _ _ _ => ⟨by positivity, balance_kernel_bounds n⟩)
  simpa only [integral_const_mul] using h

private theorem balance_terminal_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    n * balG x n ≤ √n * exp (-((x * √n)^2)/16) := by
  calc
    _ ≤ (n:ℝ) * (exp (-(x^2)/8)^n / √(n+1:ℝ)) :=
      mul_le_mul_of_nonneg_left (balG_tail hx n) (Nat.cast_nonneg _)
    _ = (n / √(n+1:ℝ)) * exp (n * (-(x^2)/8)) := by rw [Real.exp_nat_mul]; ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      · rw [div_le_iff₀ (by positivity : 0 < √(n+1:ℝ))]
        exact (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm.le.trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right one_pos.le))
            (Real.sqrt_nonneg _))
      · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

include hinf hpos hdyad in
theorem balance_terminal_limit :
    Tendsto (fun n : ℕ => (∫ d : Gap, n * balG (2*d.val) n ∂μ) /
      cappedMoment μ (√n)) atTop (𝓝 0) := by
  refine balance_error_profile μ hinf hpos hdyad (fun n x => n * balG x n)
    (fun n => continuous_const.mul (continuous_balG n)) ?_
  intro n x hx hx'
  have ha : |x| ≤ 1 := by rwa [abs_of_pos hx]
  have hb := balance_terminal_bound ha n
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (balG_nonneg ha _),
    hb.trans (balance_kernel_bounds n).1,
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans (balance_kernel_bounds n).2⟩

end ThresholdHC.SharpConstants
end

/-!
# Integrated first and second moments for the balance comparator

The surviving mass gives the expected capped cost by summation. Its
last row accounts for the exact correction to the second score moment.
A telescoping drift bound controls the higher moments on the same scale.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter Finset
open scoped Topology
open ThresholdHC.Tier6 (Gap)

private theorem balance_drift_bound {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    x^2 * (∑ n ∈ range N, (2*n+1 : ℝ)*balG x n) ≤ 8 * ∑ n ∈ range N, balG x n := by
  have aux (k : ℕ) :
      x^2 * (∑ n ∈ range k, (2*n+1 : ℝ)*balG x n) + 8*k*balG x k ≤
        8 * ∑ n ∈ range k, balG x n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
      have h := mul_le_mul_of_nonneg_left (balG_drift hx k)
        (show 0 ≤ 2*(k:ℝ)+1 by positivity)
      linarith only [ih, h, balG_decreasing hx k]
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ 8*(N:ℝ)) (balG_nonneg hx N))).trans (aux N)

private theorem balance_second_bound {x : ℝ} (hx : |x| ≤ 1) (N : ℕ)
    (hcost : (∑ n ∈ range N, balG x n) ≤ 2 * √N) :
    let V := (∑ n ∈ range N, (2*n+1 : ℝ)*balG x n) / (N : ℝ)
    0 ≤ V ∧ V ≤ 16 * √N ∧ x^2 * √N * V ≤ 16 := by
  by_cases hN : N = 0
  · simp [hN]
  have hp : (0 : ℝ) < N := by positivity
  have hh : (∑ n ∈ range N, (2*n+1 : ℝ)*balG x n) ≤ 2*N * ∑ n ∈ range N, balG x n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (balG_nonneg hx _)
    have hn' : (n:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hn
    linarith
  refine ⟨div_nonneg (sum_nonneg fun n _ => mul_nonneg (by positivity)
    (balG_nonneg hx _)) hp.le, ?_, ?_⟩
  · rw [div_le_iff₀ hp]
    refine hh.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hcost hp.le,
      mul_nonneg hp.le (Real.sqrt_nonneg (N:ℝ))]
  · rw [← mul_div_assoc, div_le_iff₀ hp]
    have h := (balance_drift_bound hx N).trans
      (mul_le_mul_of_nonneg_left hcost (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (N:ℝ)), Real.sq_sqrt hp.le]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinf hpos hdyad in
theorem balance_integrated_higher :
    Tendsto (fun N : ℕ => (∫ d : Gap,
      ∑ n ∈ range N, (2*n+1 : ℝ)*balG (2*d.val) n ∂μ) /
      (N * cappedMoment μ (√N))) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => (∫ d : Gap, balValue (2*d.val) N (fun a => a.2^4) ∂μ) /
      (N * cappedMoment μ (√N))) atTop (𝓝 0) := by
  have hc := balance_error_profile μ hinf hpos hdyad
    (fun N x => (∑ n ∈ range N, (2*n+1 : ℝ)*balG x n) / (N:ℝ)) (by intro N; fun_prop)
    (fun N x h0 hx => balance_second_bound (by rwa [abs_of_pos h0]) N
      ((balG_cap h0 hx N).2.1.trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))))
  simp only [integral_div, div_div] at hc
  refine ⟨hc, squeeze_zero ?_ ?_ hc⟩
  · intro N
    refine div_nonneg (integral_nonneg fun d => ?_)
      (mul_nonneg (by positivity) (cappedMoment_nonneg μ (sqrt_nonneg _)))
    have hx : |2*d.val| ≤ 1 := abs_le.mpr (by constructor <;> linarith [d.property.1,d.property.2])
    unfold balValue
    exact add_nonneg
      (sum_nonneg fun n _ => sum_nonneg fun k _ => mul_nonneg (balStop_nonneg hx n k)
        (by positivity))
      (sum_nonneg fun k _ => mul_nonneg (balLive_nonneg hx N k) (by positivity))
  · intro N
    exact div_le_div_of_nonneg_right (integral_mono
      (heatProfile_integrable μ (continuous_balValue N (fun a => a.2^4)))
      (heatProfile_integrable μ (show Continuous (fun x =>
        ∑ n ∈ range N, (2*n+1 : ℝ)*balG x n) by fun_prop))
      (fun d => balValue_fourth_le (abs_le.mpr (by constructor <;>
        linarith [d.property.1,d.property.2])) N))
      (mul_nonneg (by positivity) (cappedMoment_nonneg μ (sqrt_nonneg _)))

include hinf hpos hdyad in
theorem balance_integrated :
    Tendsto (fun N : ℕ => (∫ d : Gap, ∑ n ∈ range N, balG (2*d.val) n ∂μ) /
      cappedMoment μ (√N)) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ => (∫ d : Gap,
      (3*(∑ n ∈ range N, balG (2*d.val) n) - 4*N*balG (2*d.val) N)/16 ∂μ) /
      cappedMoment μ (√N)) atTop (𝓝 (3/16)) := by
  have hw : Tendsto (fun N : ℕ => (∫ d : Gap, ∑ n ∈ range N, balG (2*d.val) n ∂μ) /
      cappedMoment μ (√N)) atTop (𝓝 1) := by
    conv_rhs => rw [show (1:ℝ) = 2/2 by norm_num]
    refine integrate_capped_profile μ hinf hpos hdyad
      (fun x N => ∑ n ∈ range N, balG x n) (fun x => 2/x) 2 (by intro N; fun_prop)
      (K := 34) (L := 1) (by norm_num) one_pos ?_ ?_ ?_
    · intro x h0 hx N
      obtain ⟨hl,hu,_⟩ := balG_cap h0 hx N
      exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩
    · intro x h0 hx N M hM hm
      obtain ⟨_,hu,ht⟩ := balG_cap h0 hx N
      have hh := hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      rw [← mul_div_assoc, mul_one] at hh
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hh)]
      refine ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by norm_num)) h0.le)
      exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hM hm _)) (by norm_num)
    · intro x _ hx
      rw [sub_self, abs_zero, one_mul]
      exact Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
  refine ⟨hw, ?_⟩
  have h := ((hw.const_mul 3).sub
    ((balance_terminal_limit μ hinf hpos hdyad).const_mul 4)).div_const 16
  rw [show (3:ℝ)*1-4*0 = 3 by norm_num] at h
  refine h.congr (fun N => ?_)
  have ha := heatProfile_integrable μ
    (show Continuous (fun x => ∑ n ∈ range N, balG x n) by fun_prop)
  have hb := heatProfile_integrable μ (continuous_balG N)
  rw [integral_div, integral_sub (ha.const_mul _) (hb.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

end ThresholdHC.SharpConstants
end

/-!
# Uniform bias of the balance comparator

The absolute signed mean of a single capped call is at most one half.
The missing tail of the expected cost gives an integrable Gaussian bound
on the difference between this mean and the target.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter Finset
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

private theorem balance_signed_bounds {x q : ℝ} (h0 : 0 < x) (hx : x ≤ 1)
    (hq : q ∈ Icc (0:ℝ) 1) (N : ℕ) :
    let m := (2*q-1)*(x*(∑ n ∈ range N, balG x n)/4)
    |m| ≤ 1/2 ∧ |m + 1/2 - q| ≤ 9 * exp (-((x * √N)^2)/16) := by
  obtain ⟨hl,hu,ht⟩ := balG_cap h0 hx N
  have hh := hu.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  rw [← mul_div_assoc, mul_one, le_div_iff₀ h0] at hh
  have he : |2*q-1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hq.1,hq.2])
  let y := x*(∑ n ∈ range N, balG x n)/4
  have hy : 0 ≤ y := div_nonneg (mul_nonneg h0.le hl) (by norm_num)
  have hy' : y ≤ 1/2 := by unfold y; linarith only [hh]
  change |(2*q-1)*y| ≤ 1/2 ∧ |(2*q-1)*y + 1/2 - q| ≤ _
  constructor
  · rw [abs_mul, abs_of_nonneg hy]
    exact (mul_le_of_le_one_left hy he).trans hy'
  · rw [show (2*q-1)*y + 1/2 - q = (2*q-1)*(y-1/2) by ring, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy')]
    have h := mul_le_mul_of_nonneg_left ht h0.le
    rw [mul_sub, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne'] at h
    unfold y
    linarith only [h, exp_pos (-((x * √N)^2)/16)]

theorem balance_mean_sq_bound (q : Gap → ℝ) (_hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) (N : ℕ) :
    (∫ d : Gap, (2*q d-1)*((2*d.val)*(∑ n ∈ range N, balG (2*d.val) n)/4) ∂μ)^2 ≤ 1 := by
  have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) ((1:ℝ)/2))
    (f := fun d : Gap => (2*q d-1)*((2*d.val)*(∑ n ∈ range N, balG (2*d.val) n)/4))
    (ae_of_all _ fun d => by
      rw [Real.norm_eq_abs]
      exact (balance_signed_bounds (by linarith [d.property.1])
        (by linarith [d.property.2]) (hq d) N).1)
  rw [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] at h
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))

theorem balance_bias_bound (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) (N : ℕ) :
    let m := ∫ d : Gap, (2*q d-1)*((2*d.val)*(∑ n ∈ range N, balG (2*d.val) n)/4) ∂μ
    |m + 1/2 - signMean μ q| ≤ 9 * ∫ d : Gap, exp (-((2*d.val*√N)^2)/16) ∂μ := by
  let F (d : Gap) := (2*q d-1)*((2*d.val)*(∑ n ∈ range N, balG (2*d.val) n)/4)
  let G (d : Gap) := exp (-((2*d.val*√N)^2)/16)
  have hi : Integrable G μ :=
    (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by unfold G; fun_prop))
      (ae_of_all _ fun d => by
        rw [Real.norm_eq_abs, abs_of_pos (by unfold G; positivity)]
        exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (sq_nonneg _)) (by norm_num)))
  have hb (d : Gap) := balance_signed_bounds
    (show 0 < 2*d.val by linarith [d.property.1]) (by linarith [d.property.2]) (hq d) N
  have hf : Integrable F μ := by
    refine (integrable_const ((1:ℝ)/2)).mono' (Measurable.aestronglyMeasurable ?_)
      (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact (hb d).1)
    have hc : Continuous (fun x => x*(∑ n ∈ range N, balG x n)/4) := by fun_prop
    exact ((measurable_const.mul hm).sub measurable_const).mul
      (hc.measurable.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val)))
  have hq' := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
  have h := norm_integral_le_of_norm_le (hi.const_mul 9) (f := fun d => F d + 1/2 - q d)
    (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact (hb d).2)
  rw [Real.norm_eq_abs, integral_sub (show Integrable (fun d => F d + 1/2) μ from
    hf.add (integrable_const _)) hq', integral_add hf (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at h
  exact h

include hinf hpos hdyad in
theorem balance_bias_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ} (ht : Tendsto N l atTop)
    (q : ι → Gap → ℝ) (hm : ∀ i, Measurable (q i)) (hq : ∀ i d, q i d ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => √(N i) * ((∫ d : Gap,
      (2*q i d-1)*((2*d.val)*(∑ n ∈ range (N i), balG (2*d.val) n)/4) ∂μ)
      + 1/2 - signMean μ (q i)) / cappedMoment μ (√(N i))) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hh := ((balance_exp_limit μ hinf hpos hdyad).comp ht).const_mul 9
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (0 : ℕ))] with i hn
  have hp := cappedMoment_pos μ (by positivity : 0 < √(N i))
  simp only [Function.comp_apply]
  rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hp, ← mul_div_assoc,
    mul_left_comm (9:ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (balance_bias_bound μ (q i) (hm i) (hq i) (N i)) (Real.sqrt_nonneg _)) hp.le

end ThresholdHC.SharpConstants
end
