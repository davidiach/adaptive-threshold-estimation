import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Davis profile and sharp numerical constants

The integral in §2 satisfies the first-order equation of the manuscript.
The sign of the derivative is controlled by a strictly decreasing integrating-factor
transform. Consecutive polynomial iterates of the integral equation bracket the
profile everywhere on the nonnegative half-line. Thus the enclosures below
require neither a numerical quadrature assumption nor a series remainder estimate.
-/

noncomputable section

open Set Real

namespace ThresholdHC.SharpConstants

/-- The limiting signal in the critical posterior calculation. -/
def davisPhi (y : ℝ) : ℝ := exp (-(y ^ 2 / 2)) * ∫ u in (0 : ℝ)..y, exp (u ^ 2 / 2)

/-- The untruncated scaling profile in the heat walk. -/
def davisH (y : ℝ) : ℝ := 1 - y * davisPhi y

@[simp] theorem davisPhi_zero : davisPhi 0 = 0 := by simp [davisPhi]

@[simp] theorem davisH_zero : davisH 0 = 1 := by simp [davisH]

theorem davisPhi_pos {y : ℝ} (hy : 0 < y) : 0 < davisPhi y := by
  apply mul_pos (exp_pos _)
  exact intervalIntegral.integral_pos hy (by fun_prop)
    (fun _ _ => (exp_pos _).le) ⟨0, left_mem_Icc.mpr hy.le, exp_pos _⟩

theorem davisPhi_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ davisPhi y := by
  rcases hy.eq_or_lt with rfl | hy
  · exact davisPhi_zero.ge
  · exact (davisPhi_pos hy).le

theorem davisPhi_nonpos {y : ℝ} (hy : y ≤ 0) : davisPhi y ≤ 0 := by
  unfold davisPhi
  rw [intervalIntegral.integral_symm]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (neg_nonpos.mpr (intervalIntegral.integral_nonneg_of_forall hy (fun _ => (exp_pos _).le)))

theorem davisPhi_hasDerivAt (y : ℝ) : HasDerivAt davisPhi (davisH y) y := by
  have hc : Continuous (fun u : ℝ => exp (u ^ 2 / 2)) := by fun_prop
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : HasDerivAt (fun u : ℝ => exp (-(u ^ 2 / 2))) (-y * exp (-(y ^ 2 / 2))) y := by
    convert (((hasDerivAt_pow 2 y).div_const 2).neg.exp) using 1
    norm_num
    ring
  convert he.mul hi using 1
  · rfl
  unfold davisH davisPhi
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ring

theorem davisH_hasDerivAt (y : ℝ) :
    HasDerivAt davisH (-davisPhi y - y * davisH y) y := by
  convert ((hasDerivAt_id' y).mul (davisPhi_hasDerivAt y)).const_sub 1 using 1
  · rfl
  ring

@[fun_prop] theorem continuous_davisPhi : Continuous davisPhi :=
  continuous_iff_continuousAt.mpr fun y => (davisPhi_hasDerivAt y).continuousAt

@[fun_prop] theorem continuous_davisH : Continuous davisH :=
  continuous_iff_continuousAt.mpr fun y => (davisH_hasDerivAt y).continuousAt

theorem davisH_second (y : ℝ) :
    HasDerivAt (deriv davisH) (-y * deriv davisH y - 2 * davisH y) y := by
  have e : deriv davisH = fun z => -davisPhi z - z * davisH z :=
    funext fun z => (davisH_hasDerivAt z).deriv
  rw [e]
  convert (davisPhi_hasDerivAt y).neg.sub
    ((hasDerivAt_id' y).mul (davisH_hasDerivAt y)) using 1
  ring

theorem davisH_integral (y : ℝ) : (∫ x in (0 : ℝ)..y, davisH x) = davisPhi y := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => davisPhi_hasDerivAt x) (continuous_davisH.intervalIntegrable 0 y),
    davisPhi_zero, sub_zero]

/-- The integrating factor turns the zero-finding problem into a monotone one. -/
theorem davisH_weighted_strictAnti :
    StrictAntiOn (fun y : ℝ => exp (y ^ 2 / 2) * davisH y) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by fun_prop)
  rw [interior_Ici]
  intro y hy
  have hd : HasDerivAt (fun x : ℝ => exp (x ^ 2 / 2) * davisH x)
      (-(exp (y ^ 2 / 2) * davisPhi y)) y := by
    convert ((hasDerivAt_pow 2 y).div_const 2).exp.mul (davisH_hasDerivAt y) using 1
    norm_num
    ring
  rw [hd.deriv]
  exact neg_neg_of_pos (mul_pos (exp_pos _) (davisPhi_pos hy))

/- The n-term approximation is the nth Picard iterate starting from zero. -/
private def davisPoly (n : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j * y ^ (2 * j + 1) / (Nat.doubleFactorial (2 * j + 1) : ℝ)

private theorem davisPoly_succ (n : ℕ) (y : ℝ) :
    davisPoly (n+1) y = davisPoly n y +
      (-1 : ℝ) ^ n * y ^ (2 * n + 1) / (Nat.doubleFactorial (2 * n + 1) : ℝ) := by
  rw [davisPoly, Finset.sum_range_succ, davisPoly]

private theorem davisPoly_hasDerivAt (n : ℕ) (y : ℝ) :
    HasDerivAt (davisPoly (n+1)) (1 - y * davisPoly n y) y := by
  induction n with
  | zero =>
    have he : davisPoly 1 = fun x => x := by ext x; simp [davisPoly, Nat.doubleFactorial]
    rw [he]
    simpa [davisPoly] using hasDerivAt_id' y
  | succ n ih =>
    have step : HasDerivAt
        (fun z : ℝ => (-1 : ℝ) ^ (n + 1) * z ^ (2 * (n + 1) + 1) /
          (Nat.doubleFactorial (2 * (n + 1) + 1) : ℝ))
        (-y * ((-1 : ℝ) ^ n * y ^ (2 * n + 1) / (Nat.doubleFactorial (2 * n + 1) : ℝ))) y := by
      convert ((hasDerivAt_pow (2 * (n+1) + 1) y).const_mul ((-1 : ℝ) ^ (n+1))).div_const
        (Nat.doubleFactorial (2 * (n+1) + 1) : ℝ) using 1
      rw [show 2 * (n+1) + 1 = 2 * n + 1 + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * n + 1 + 2 - 1 = 2 * n + 1 + 1 by omega, pow_succ (-1 : ℝ), pow_succ y (2*n+1)]
      push_cast
      field_simp
    convert ih.add step using 1
    · exact funext (davisPoly_succ (n+1))
    · rw [davisPoly_succ]
      ring

private theorem davisPoly_integral (n : ℕ) (y : ℝ) :
    (∫ x in (0 : ℝ)..y, 1 - x * davisPoly n x) = davisPoly (n+1) y := by
  have hc : Continuous (davisPoly n) := by unfold davisPoly; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => davisPoly_hasDerivAt n x)
    ((continuous_const.sub (continuous_id.mul hc)).intervalIntegrable 0 y)]
  simp [davisPoly]

private theorem davisPoly_upper (n : ℕ) (h : ∀ x : ℝ, 0 ≤ x → davisPoly n x ≤ davisPhi x)
    (y : ℝ) (hy : 0 ≤ y) : davisPhi y ≤ davisPoly (n+1) y := by
  rw [← davisPoly_integral, ← davisH_integral]
  apply intervalIntegral.integral_mono_on hy (continuous_davisH.intervalIntegrable 0 y)
    (Continuous.intervalIntegrable (by unfold davisPoly; fun_prop) _ _)
  exact fun x hx => sub_le_sub_left (mul_le_mul_of_nonneg_left (h x hx.1) hx.1) 1

private theorem davisPoly_lower (n : ℕ) (h : ∀ x : ℝ, 0 ≤ x → davisPhi x ≤ davisPoly n x)
    (y : ℝ) (hy : 0 ≤ y) : davisPoly (n+1) y ≤ davisPhi y := by
  rw [← davisPoly_integral, ← davisH_integral]
  apply intervalIntegral.integral_mono_on hy
    (Continuous.intervalIntegrable (by unfold davisPoly; fun_prop) _ _)
    (continuous_davisH.intervalIntegrable 0 y)
  exact fun x hx => sub_le_sub_left (mul_le_mul_of_nonneg_left (h x hx.1) hx.1) 1

private theorem davisPoly_even (n : ℕ) :
    ∀ y : ℝ, 0 ≤ y → davisPoly (2*n) y ≤ davisPhi y := by
  induction n with
  | zero => simpa [davisPoly] using fun (y : ℝ) (hy : 0 ≤ y) => davisPhi_nonneg hy
  | succ n ih =>
    rw [Nat.mul_succ]
    exact davisPoly_lower _ (davisPoly_upper _ ih)

set_option maxHeartbeats 4000000 in
private theorem davisH_lower_endpoint : 0 < davisH 1.30692972771928 := by
  have bound := davisPoly_upper _ (davisPoly_even 8) 1.30692972771928 (by norm_num)
  unfold davisH
  apply sub_pos.mpr
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by norm_num)) ?_
  norm_num [davisPoly, Finset.sum_range_succ, Nat.doubleFactorial]

set_option maxHeartbeats 4000000 in
private theorem davisH_upper_endpoint : davisH 1.30692972771929 < 0 := by
  have bound := davisPoly_even 8 1.30692972771929 (by norm_num)
  unfold davisH
  apply sub_neg.mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left bound (by norm_num))
  norm_num [davisPoly, Finset.sum_range_succ, Nat.doubleFactorial]

private theorem davis_root_exists :
    ∃ a : ℝ, a ∈ Ioo 1.30692972771928 1.30692972771929 ∧ davisH a = 0 := by
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc'
    (show (1.30692972771928 : ℝ) ≤ 1.30692972771929 by norm_num) continuous_davisH.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨davisH_upper_endpoint.le, davisH_lower_endpoint.le⟩)
  exact ⟨a, ⟨ha.1.lt_of_ne (by rintro rfl; exact davisH_lower_endpoint.ne e.symm),
    ha.2.lt_of_ne (by rintro rfl; exact davisH_upper_endpoint.ne e)⟩, e⟩

/-- The positive root from equation (2). -/
def davisAlpha : ℝ := Classical.choose davis_root_exists

theorem davisAlpha_bounds : 1.30692972771928 < davisAlpha ∧ davisAlpha < 1.30692972771929 :=
  (Classical.choose_spec davis_root_exists).1

theorem davisAlpha_pos : 0 < davisAlpha :=
  lt_trans (by norm_num) davisAlpha_bounds.1

@[simp] theorem davisH_alpha : davisH davisAlpha = 0 :=
  (Classical.choose_spec davis_root_exists).2

theorem davisAlpha_root : davisAlpha * davisPhi davisAlpha = 1 :=
  (sub_eq_zero.mp davisH_alpha).symm

theorem davisAlpha_unique {y : ℝ} (hy : 0 < y) (h : y * davisPhi y = 1) : y = davisAlpha := by
  apply davisH_weighted_strictAnti.injOn hy.le davisAlpha_pos.le
  have he : davisH y = 0 := by rw [davisH, h, sub_self]
  simp [he]

theorem davisAlpha_existsUnique : ∃! y : ℝ, 0 < y ∧ y * davisPhi y = 1 :=
  ⟨davisAlpha, ⟨davisAlpha_pos, davisAlpha_root⟩, fun _ hy => davisAlpha_unique hy.1 hy.2⟩

theorem davisPhi_alpha : davisPhi davisAlpha = 1 / davisAlpha :=
  (eq_div_iff davisAlpha_pos.ne').mpr (by rw [mul_comm, davisAlpha_root])

theorem davisH_pos {y : ℝ} (hy : 0 ≤ y) (ha : y < davisAlpha) : 0 < davisH y := by
  have h := davisH_weighted_strictAnti hy davisAlpha_pos.le ha
  dsimp at h
  rw [davisH_alpha, mul_zero] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem davisH_neg {y : ℝ} (ha : davisAlpha < y) : davisH y < 0 := by
  have h := davisH_weighted_strictAnti davisAlpha_pos.le (davisAlpha_pos.trans ha).le ha
  dsimp at h
  rw [davisH_alpha, mul_zero] at h
  exact neg_of_mul_neg_right h (exp_pos _).le

theorem davisPhi_strictMono : StrictMonoOn davisPhi (Icc 0 davisAlpha) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_davisPhi.continuousOn
  rw [interior_Icc]
  intro y hy
  rw [(davisPhi_hasDerivAt y).deriv]
  exact davisH_pos hy.1.le hy.2

theorem davisPhi_strictAnti : StrictAntiOn davisPhi (Ici davisAlpha) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) continuous_davisPhi.continuousOn
  rw [interior_Ici]
  intro y hy
  rw [(davisPhi_hasDerivAt y).deriv]
  exact davisH_neg hy

/-- Strict global maximum of the signal, including negative arguments. -/
theorem davisPhi_lt_max {y : ℝ} (hy : y ≠ davisAlpha) : davisPhi y < 1 / davisAlpha := by
  rw [← davisPhi_alpha]
  by_cases hp : 0 ≤ y
  · rcases lt_or_gt_of_ne hy with h | h
    · exact davisPhi_strictMono ⟨hp, h.le⟩ ⟨davisAlpha_pos.le, le_rfl⟩ h
    · exact davisPhi_strictAnti (mem_Ici.mpr le_rfl) h.le h
  · exact lt_of_le_of_lt (davisPhi_nonpos (le_of_not_ge hp)) (davisPhi_pos davisAlpha_pos)

theorem davisPhi_le_max (y : ℝ) : davisPhi y ≤ 1 / davisAlpha := by
  by_cases he : y = davisAlpha
  · exact he ▸ davisPhi_alpha.le
  · exact (davisPhi_lt_max he).le

theorem davisH_deriv_alpha : HasDerivAt davisH (-(1 / davisAlpha)) davisAlpha := by
  simpa [davisPhi_alpha] using davisH_hasDerivAt davisAlpha

theorem davisH_integral_alpha : (∫ x in (0 : ℝ)..davisAlpha, davisH x) = 1 / davisAlpha :=
  (davisH_integral davisAlpha).trans davisPhi_alpha

/-- The leading boundary coefficient for the doubled score in §6. -/
def davisBeta : ℝ := √(2 / π) * davisAlpha ^ 2 * exp (-(davisAlpha ^ 2 / 2))

theorem davisBeta_pos : 0 < davisBeta := by
  have := davisAlpha_pos
  unfold davisBeta
  positivity

theorem davis_heat_rms_bounds :
    0.32673243 < davisAlpha / 4 ∧ davisAlpha / 4 < 0.32673244 := by
  obtain ⟨l, u⟩ := davisAlpha_bounds
  constructor <;> linarith

theorem davis_balance_rms_bounds : 0.43301270 < √3 / 4 ∧ √3 / 4 < 0.43301271 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have he := Real.sqrt_nonneg 3
  constructor <;> nlinarith

theorem davis_truncated_product_bounds :
    0.10675408 < davisAlpha ^ 2 / 16 ∧ davisAlpha ^ 2 / 16 < 0.10675409 := by
  obtain ⟨l, u⟩ := davisAlpha_bounds
  constructor <;> nlinarith

theorem davis_rms_ratio_bounds :
    0.75455623 < davisAlpha / √3 ∧ davisAlpha / √3 < 0.75455624 := by
  obtain ⟨l, u⟩ := davisAlpha_bounds
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have he := Real.sqrt_nonneg 3
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> nlinarith

theorem davis_work_ratio :
    ((davisAlpha / 4) / (√3 / 4)) ^ 2 = davisAlpha ^ 2 / 3 := by
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Savings from the squared ratio of the two limiting RMS coefficients. -/
theorem davis_work_saving_bounds :
    0.43064489 < 1 - davisAlpha ^ 2 / 3 ∧ 1 - davisAlpha ^ 2 / 3 < 0.43064490 := by
  obtain ⟨l, u⟩ := davisAlpha_bounds
  constructor <;> nlinarith

end ThresholdHC.SharpConstants
end

/-!
# The boundary profile of the heat score

We remove the common zero of the numerator and denominator using divided
differences. The resulting analytic profile solves the limiting score equation,
including at the boundary. This yields the cancellation of its first derivative.
-/

noncomputable section

open Real Set Filter Topology

namespace ThresholdHC.SharpConstants

/-- Restrict an entire primitive to the real axis to see analyticity of the integral. -/
theorem analyticAt_davisPhi (y : ℝ) : AnalyticAt ℝ davisPhi y := by
  have hd : Differentiable ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2)) := by fun_prop
  obtain ⟨p, hp0, hp⟩ := hd.isExactOn_univ.with_val_at 0 0
  have hc : Differentiable ℂ p := fun z => (hp z (mem_univ z)).differentiableAt
  have hr (x : ℝ) : HasDerivAt (fun t : ℝ => (p t).re) (exp (x ^ 2 / 2)) x := by
    convert (hp x (mem_univ _)).real_of_complex using 1
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hi : (fun t : ℝ => ∫ x in (0 : ℝ)..t, exp (x ^ 2 / 2)) = fun t : ℝ => (p t).re := by
    funext t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hr x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [hp0]
  have ha := (hc.analyticAt (y : ℂ)).re_ofReal
  rw [← hi] at ha
  exact AnalyticAt.mul (by fun_prop) ha

theorem analyticAt_davisH (y : ℝ) : AnalyticAt ℝ davisH y :=
  analyticAt_const.sub (analyticAt_id.mul (analyticAt_davisPhi y))

/-- The signed weight profile on the positive half-line. -/
def davisF (y : ℝ) : ℝ :=
  √(2 / π) * (exp (-(y ^ 2 / 2)) - davisAlpha * exp (-(davisAlpha ^ 2 / 2)) * davisPhi y)

/-- The quotient with the common zero at the positive root removed. -/
def davisG (y : ℝ) : ℝ := dslope davisF davisAlpha y / dslope davisH davisAlpha y

/-- The differential operator used to compare score and barrier residuals. -/
def davisL (κ : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  1/2 * davisH y * (κ * G y - y * deriv G y - deriv (deriv G) y) - deriv davisH y * deriv G y

@[simp] theorem davisF_alpha : davisF davisAlpha = 0 := by
  unfold davisF
  rw [mul_right_comm davisAlpha _ (davisPhi _), davisAlpha_root, one_mul, sub_self, mul_zero]

@[simp] theorem davisF_zero : davisF 0 = √(2 / π) := by simp [davisF]

theorem analyticAt_davisF (y : ℝ) : AnalyticAt ℝ davisF y := by
  have h := analyticAt_davisPhi y
  unfold davisF
  fun_prop

theorem davisF_hasDerivAt (y : ℝ) : HasDerivAt davisF
    (-y * davisF y - √(2 / π) * davisAlpha * exp (-(davisAlpha ^ 2 / 2))) y := by
  have he := ((hasDerivAt_pow 2 y).div_const 2).neg.exp
  convert (he.sub ((davisPhi_hasDerivAt y).const_mul
    (davisAlpha * exp (-(davisAlpha ^ 2 / 2))))).const_mul (√(2 / π)) using 1
  · rfl
  · unfold davisF davisH
    norm_num
    ring

theorem davisF_second (y : ℝ) :
    HasDerivAt (deriv davisF) (-y * deriv davisF y - davisF y) y := by
  have e : deriv davisF = fun z =>
      -z * davisF z - √(2 / π) * davisAlpha * exp (-(davisAlpha ^ 2 / 2)) :=
    funext fun z => (davisF_hasDerivAt z).deriv
  rw [e]
  convert ((hasDerivAt_id' y).neg.mul (davisF_hasDerivAt y)).sub_const
    (√(2 / π) * davisAlpha * exp (-(davisAlpha ^ 2 / 2))) using 1
  simp only [Pi.neg_apply]
  ring

theorem davisH_dslope_ne {y : ℝ} (hy : 0 ≤ y) : dslope davisH davisAlpha y ≠ 0 := by
  by_cases he : y = davisAlpha
  · rw [he, dslope_same, davisH_deriv_alpha.deriv]
    exact neg_ne_zero.mpr (one_div_ne_zero davisAlpha_pos.ne')
  have hh : davisH y ≠ 0 := by
    rcases lt_or_gt_of_ne he with h | h
    · exact (davisH_pos hy h).ne'
    · exact (davisH_neg h).ne
  intro h
  have h' := sub_smul_dslope davisH davisAlpha y
  simp [h, hh.symm] at h'

theorem analyticAt_davisG {y : ℝ} (hy : 0 ≤ y) : AnalyticAt ℝ davisG y :=
  ((analyticAt_davisF y).dslope _).div ((analyticAt_davisH y).dslope _) (davisH_dslope_ne hy)

/-- On a neighborhood of each nonnegative argument F equals H times G. -/
theorem davisF_factor {y : ℝ} (hy : 0 ≤ y) : davisF =ᶠ[𝓝 y] davisH * davisG := by
  filter_upwards [((analyticAt_davisH y).dslope davisAlpha).continuousAt.eventually_ne
    (davisH_dslope_ne hy)] with x hx
  have hf := sub_smul_dslope davisF davisAlpha x
  have hh := sub_smul_dslope davisH davisAlpha x
  simp only [smul_eq_mul, davisF_alpha, davisH_alpha, sub_zero] at hf hh
  rw [Pi.mul_apply, davisG, ← hf, ← hh, mul_assoc, mul_div_cancel₀ _ hx]

theorem davisG_quotient {y : ℝ} (hy : 0 ≤ y) (ha : y ≠ davisAlpha) :
    davisG y = davisF y / davisH y := by
  have hh : davisH y ≠ 0 := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact (davisH_pos hy h).ne'
    · exact (davisH_neg h).ne
  rw [(davisF_factor hy).eq_of_nhds, Pi.mul_apply, mul_div_cancel_left₀ _ hh]

@[simp] theorem davisG_zero : davisG 0 = √(2 / π) := by
  rw [davisG_quotient le_rfl davisAlpha_pos.ne, davisF_zero, davisH_zero, div_one]

@[simp] theorem davisG_alpha : davisG davisAlpha = davisBeta := by
  rw [davisG, dslope_same, dslope_same, (davisF_hasDerivAt _).deriv,
    davisH_deriv_alpha.deriv, davisF_alpha, davisBeta]
  have hp := davisAlpha_pos
  field_simp
  ring

/-- Substitution of F = H G into the two second-order equations. -/
theorem davisL_davisG {y : ℝ} (hy : 0 ≤ y) : davisL 1 davisG y = 0 := by
  have hg := analyticAt_davisG hy
  have hh := analyticAt_davisH y
  have h := davisF_factor hy
  have hp : deriv davisF =ᶠ[𝓝 y] deriv davisH * davisG + davisH * deriv davisG := by
    refine h.deriv.trans ?_
    filter_upwards [hg.eventually_analyticAt] with x hx
    exact deriv_mul (analyticAt_davisH x).differentiableAt hx.differentiableAt
  have he := (davisF_second y).deriv
  rw [hp.deriv_eq, deriv_add
    (hh.deriv.differentiableAt.mul hg.differentiableAt)
    (hh.differentiableAt.mul hg.deriv.differentiableAt),
    deriv_mul hh.deriv.differentiableAt hg.differentiableAt,
    deriv_mul hh.differentiableAt hg.deriv.differentiableAt,
    (davisH_second y).deriv, h.eq_of_nhds, hp.eq_of_nhds] at he
  simp only [Pi.mul_apply, Pi.add_apply] at he
  unfold davisL
  linarith

theorem davisG_deriv_alpha : HasDerivAt davisG 0 davisAlpha := by
  apply (analyticAt_davisG davisAlpha_pos.le).differentiableAt.hasDerivAt.congr_deriv
  have h := davisL_davisG davisAlpha_pos.le
  rw [davisL, davisH_alpha, davisH_deriv_alpha.deriv, mul_zero, zero_mul,
    zero_sub, neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (one_div_ne_zero davisAlpha_pos.ne'))

theorem davisL_barrier (y : ℝ) :
    davisL 0 (fun z => 3*z-z^2) y =
      davisH y * (1 - 3*y/2 + y^2) - deriv davisH y * (3-2*y) := by
  have hp : deriv (fun z : ℝ => 3*z-z^2) = fun z => 3-2*z := by
    funext x
    simpa using! (((hasDerivAt_id' x).const_mul 3).sub (hasDerivAt_pow 2 x)).deriv
  rw [davisL, hp, (((hasDerivAt_id' y).const_mul 2).const_sub 3).deriv]
  ring

theorem davisL_barrier_pos {y : ℝ} (hy : 0 ≤ y) (ha : y ≤ davisAlpha) :
    0 < davisL 0 (fun z => 3*z-z^2) y := by
  rw [davisL_barrier, (davisH_hasDerivAt _).deriv]
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have hh : 0 ≤ davisH y := by
    rcases ha.eq_or_lt with rfl | ha
    · exact davisH_alpha.ge
    · exact (davisH_pos hy.le ha).le
  have ht : 0 < 3 - 2 * y := by linarith [davisAlpha_bounds.2]
  have hp : 0 < 1 - 3*y/2 + y^2 := by nlinarith [sq_nonneg (y - 3/4)]
  have hn : -davisPhi y - y * davisH y < 0 :=
    sub_neg.mpr ((neg_neg_of_pos (davisPhi_pos hy)).trans_le (mul_nonneg hy.le hh))
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hn ht).trans_le (mul_nonneg hh hp.le))

/-- Uniformly positive margin on a slightly enlarged interval. -/
theorem davisL_barrier_margin :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Icc 0 (davisAlpha + ε),
      ε ≤ davisL 0 (fun z => 3*z-z^2) y := by
  let L : ℝ → ℝ := davisL 0 (fun z => 3*z-z^2)
  have hc : Continuous L := by
    have e : L = fun y => davisH y * (1 - 3*y/2 + y^2) -
        (-davisPhi y - y * davisH y) * (3-2*y) := by
      funext y
      rw [← (davisH_hasDerivAt y).deriv]
      exact davisL_barrier y
    rw [e]
    fun_prop
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr davisAlpha_pos.le) hc.continuousOn
  have hp : 0 < L x := davisL_barrier_pos hx.1 hx.2
  obtain ⟨δ, hd, hd'⟩ := Metric.continuousAt_iff.mp
    (hc.continuousAt (x := davisAlpha)) (L x/2) (by positivity)
  refine ⟨min (δ/2) (L x/2), by positivity, ?_⟩
  intro y hy
  have h1 := min_le_left (δ/2) (L x/2)
  have h2 := min_le_right (δ/2) (L x/2)
  rw [mem_Icc] at hy
  apply h2.trans
  rcases le_total y davisAlpha with ha | ha
  · exact (half_le_self hp.le).trans (hmin (show y ∈ Icc 0 davisAlpha from ⟨hy.1, ha⟩))
  · have hb := hd' (show dist y davisAlpha < δ by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ha)]
      linarith)
    rw [Real.dist_eq, abs_lt] at hb
    change L x / 2 ≤ L y
    linarith [show L x ≤ L davisAlpha from hmin (right_mem_Icc.mpr davisAlpha_pos.le)]

end ThresholdHC.SharpConstants
end

/-!
# Uniform expansion of the two parent coordinates

A cubic remainder suffices for comparison with a fixed multiple of the
strict barrier. The expansion is uniform right up to a parent at zero.
-/

noncomputable section

open Real Set Filter Topology
open scoped ContDiff

namespace ThresholdHC.SharpConstants

/-- At κ=0 this shifts the barrier to a parent and at κ=1 it also
accounts for the change in scale of the score. -/
def davisParent (κ : ℝ) (G : ℝ → ℝ) (y t : ℝ) : ℝ :=
  (1 + κ * (√(1 - t^2) - 1)) * G ((y+t)/√(1 - t^2))

@[simp] theorem davisParent_zero (κ : ℝ) (G : ℝ → ℝ) (y : ℝ) :
    davisParent κ G y 0 = G y := by simp [davisParent]

private theorem davisParent_diff {G : ℝ → ℝ} (κ : ℝ)
    (hG : ∀ x : ℝ, 0 ≤ x → AnalyticAt ℝ G x) {y t : ℝ} (ht : |t| ≤ 1/2) (hy : 0 ≤ y+t) :
    ContDiffAt ℝ ∞ (Function.uncurry (davisParent κ G)) (y,t) := by
  have hp : 0 < 1-t^2 := by rw [abs_le] at ht; nlinarith
  have hr : 0 < √(1-t^2) := by positivity
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √(1-p.2^2)) (y,t) :=
    ContDiffAt.sqrt (by fun_prop) hp.ne'
  have hu : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1+p.2)/√(1-p.2^2)) (y,t) :=
    (contDiffAt_fst.add contDiffAt_snd).div hc hr.ne'
  exact (contDiffAt_const.add (contDiffAt_const.mul (hc.sub contDiffAt_const))).mul
    ((hG _ (div_nonneg hy hr.le)).contDiffAt.comp (y,t) hu)

private theorem davisParent_derivatives {G : ℝ → ℝ} (κ : ℝ)
    {y : ℝ} (hg : AnalyticAt ℝ G y) :
    deriv (davisParent κ G y) 0 = deriv G y ∧
    deriv (deriv (davisParent κ G y)) 0 = deriv (deriv G) y + y * deriv G y - κ * G y := by
  let r (t : ℝ) := √(1-t^2)
  let v (t : ℝ) := -t/r t
  let u (t : ℝ) := (y+t)/r t
  let d (t : ℝ) := (r t - (y+t)*v t)/(r t)^2
  have hr0 : r 0 = 1 := by simp [r]
  have hv0 : v 0 = 0 := by simp [v]
  have hu0 : u 0 = y := by simp [u, hr0]
  have hd0 : d 0 = 1 := by simp [d, hr0, hv0]
  have hr (t : ℝ) (ht : 0 < 1-t^2) : HasDerivAt r (v t) t := by
    convert ((hasDerivAt_pow 2 t).const_sub 1).sqrt ht.ne' using 1
    unfold v r
    norm_num
    ring
  have hr' := hr 0 (by norm_num)
  have hn : r 0 ≠ 0 := by simp [hr0]
  have hv : HasDerivAt v (-1) 0 := by
    convert (hasDerivAt_id' (0:ℝ)).neg.div hr' hn using 1
    simp [hr0]
  have hu (t : ℝ) (ht : 0 < 1-t^2) : HasDerivAt u (d t) t := by
    convert ((hasDerivAt_id' t).const_add y).div (hr t ht) (sqrt_pos.mpr ht).ne' using 1
    simp [d]
  have hu' := hu 0 (by norm_num)
  have hd : HasDerivAt d y 0 := by
    convert (hr'.sub (((hasDerivAt_id' (0:ℝ)).const_add y).mul hv)).div
      (hr'.pow 2) (pow_ne_zero _ hn) using 1
    simp [hr0, hv0]
  have hge : AnalyticAt ℝ G (u 0) := hu0.symm ▸ hg
  have he : deriv (davisParent κ G y) =ᶠ[𝓝 0] fun t =>
      κ*v t * G (u t) + (1+κ*(r t-1)) * (deriv G (u t)*d t) := by
    have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1-t^2 :=
      (continuous_const.sub (continuous_id.pow 2)).continuousAt.eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hp, hu'.continuousAt.eventually hge.eventually_analyticAt] with t ht ht'
    exact (((((hr t ht).sub_const 1).const_mul κ).const_add 1).mul
      (ht'.differentiableAt.hasDerivAt.comp t (hu t ht))).deriv
  constructor
  · rw [he.eq_of_nhds]
    simp [hv0, hu0, hr0, hd0]
  · rw [he.deriv_eq]
    have h := ((hv.const_mul κ).mul (hge.differentiableAt.hasDerivAt.comp 0 hu')).add
      ((((hr'.sub_const 1).const_mul κ).const_add 1).mul
        ((hge.deriv.differentiableAt.hasDerivAt.comp 0 hu').mul hd))
    refine h.deriv.trans ?_
    simp [Function.comp_def, hv0, hu0, hr0, hd0]
    ring

private theorem davis_partial_diff {F : ℝ → ℝ → ℝ} {y t : ℝ}
    (h : ContDiffAt ℝ ∞ (Function.uncurry F) (y,t)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun x => deriv (F x))) (y,t) := by
  have hf : ContDiffAt ℝ ∞ (Function.uncurry (fun p : ℝ × ℝ => F p.1)) ((y,t),t) :=
    h.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) ((y,t),t) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hf.fderiv contDiffAt_snd (by simp : (∞:WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffAt_const

private theorem davis_taylor_second {f : ℝ → ℝ} {t M : ℝ} (ht : t ≠ 0)
    (hf : ∀ z ∈ uIcc 0 t, ContDiffAt ℝ ∞ f z)
    (hb : ∀ z ∈ uIcc 0 t, |deriv (deriv (deriv f)) z| ≤ M) :
    |f t - (f 0 + t * deriv f 0 + t^2/2 * deriv (deriv f) 0)| ≤ M * |t|^3 := by
  have hu := uniqueDiffOn_uIcc ht.symm
  have hz : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  obtain ⟨z, hzt, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) ht.symm
    (f := f) (fun z hz => ((hf z hz).of_le (by norm_cast)).contDiffWithinAt)
  have e (k : ℕ) : iteratedDerivWithin k f (uIcc 0 t) 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 hz).of_le (by simp)) hz
  have hp : taylorWithinEval f 2 (uIcc 0 t) 0 t =
      f 0 + t * deriv f 0 + t^2/2 * deriv (deriv f) 0 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, e, iteratedDeriv_succ, Nat.factorial]
    left; ring
  rw [← hp, he]
  have hz' := hb z ⟨hzt.1.le, hzt.2.le⟩
  norm_num [iteratedDeriv_succ, Nat.factorial, abs_div, abs_mul, abs_pow]
  linarith [mul_le_mul_of_nonneg_right hz' (show 0 ≤ |t|^3 by positivity),
    show 0 ≤ |deriv (deriv (deriv f)) z| * |t|^3 by positivity]

theorem davisParent_taylor (κ : ℝ) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, 0 ≤ x → AnalyticAt ℝ G x) :
    ∃ M : ℝ, 0 < M ∧ ∀ y t : ℝ, 0 ≤ y → y ≤ 3 → |t| ≤ 1/2 → 0 ≤ y+t →
      |davisParent κ G y t - (G y + t * deriv G y +
        t^2/2 * (deriv (deriv G) y + y * deriv G y - κ * G y))| ≤ M * |t|^3 := by
  let S := (Icc (0:ℝ) 3 ×ˢ Icc (-(1/2:ℝ)) (1/2)) ∩ {p : ℝ × ℝ | 0 ≤ p.1 + p.2}
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.add continuous_snd))
  let F := davisParent κ G
  let f (p : ℝ × ℝ) := |deriv (deriv (deriv (F p.1))) p.2|
  have hc : ContinuousOn f S := by
    rintro ⟨y,t⟩ h
    have h' := davisParent_diff κ hG (abs_le.mpr h.1.2) h.2
    exact (davis_partial_diff (davis_partial_diff (davis_partial_diff h'))).continuousAt.abs.continuousWithinAt
  have hn : (0,0) ∈ S := by norm_num [S]
  obtain ⟨p, _, hp⟩ := hs.exists_isMaxOn ⟨_, hn⟩ hc
  refine ⟨f p + 1, by unfold f; positivity, ?_⟩
  intro y t hy hy' ht ht'
  by_cases h : t = 0
  · simp [h]
  have hmem (z : ℝ) (hz : z ∈ uIcc 0 t) : (y,z) ∈ S := by
    rw [abs_le] at ht
    rw [mem_uIcc] at hz
    refine ⟨⟨⟨hy, hy'⟩, ?_⟩, ?_⟩
    · change -(1/2:ℝ) ≤ z ∧ z ≤ 1/2
      rcases hz with hz | hz <;> constructor <;> linarith
    · change 0 ≤ y + z
      rcases hz with hz | hz <;> linarith
  have hf (z : ℝ) (hz : z ∈ uIcc 0 t) : ContDiffAt ℝ ∞ (F y) z := by
    have h' := davisParent_diff κ hG (abs_le.mpr (hmem z hz).1.2) (hmem z hz).2
    exact h'.comp (f := fun x => (y,x)) z (contDiffAt_const.prodMk contDiffAt_id)
  have he := davis_taylor_second h hf (M := f p + 1) (fun z hz =>
    (show f (y,z) ≤ f p from hp (hmem z hz)).trans (by linarith))
  obtain ⟨h1, h2⟩ := davisParent_derivatives κ (hG y hy)
  unfold F at he
  rw [davisParent_zero, h1, h2] at he
  exact he

end ThresholdHC.SharpConstants
end
