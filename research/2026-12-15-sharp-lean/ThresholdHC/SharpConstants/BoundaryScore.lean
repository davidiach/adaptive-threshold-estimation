import Mathlib.Tactic.LinearCombination
import ThresholdHC.SharpConstants.DavisFunction
import ThresholdHC.SharpConstants.HeatWalk

/-!
# Uniform approximation of the discrete heat profile

The scaled recurrence for Q is the trapezoidal rule with step 2/√m
for the initial value problem φ' = 1 - y φ. Its error propagation factor
is between zero and one on the lattice. This gives a direct proof of both
scaling estimates in §5, including the first outer parent.
-/

noncomputable section

open Real Set

namespace ThresholdHC.SharpConstants

private theorem davis_trapezoid {a b M : ℝ} (hab : a < b)
    (hM : ∀ x ∈ Icc a b, |deriv (deriv davisH) x| ≤ M) :
    |davisPhi b - davisPhi a - (b-a)/2 * (davisH a + davisH b)| ≤ M * (b-a)^3 / 2 := by
  let R (x : ℝ) := davisPhi x - davisPhi a - (x-a)/2 * (davisH a + davisH x)
  let D (x : ℝ) := (davisH x - davisH a - (x-a) * deriv davisH x)/2
  have hr (x : ℝ) : HasDerivAt R (D x) x := by
    have hh := (analyticAt_davisH x).differentiableAt.hasDerivAt
    convert ((davisPhi_hasDerivAt x).sub_const (davisPhi a)).sub
      ((((hasDerivAt_id' x).sub_const a).div_const 2).mul (hh.const_add (davisH a))) using 1
    · unfold D
      ring
  have hd (x : ℝ) : HasDerivAt D (-(x-a) * deriv (deriv davisH) x / 2) x := by
    have hh := analyticAt_davisH x
    convert ((hh.differentiableAt.hasDerivAt.sub_const (davisH a)).sub
      (((hasDerivAt_id' x).sub_const a).mul hh.deriv.differentiableAt.hasDerivAt)).div_const 2
      using 1
    · ring
  obtain ⟨c, hc, hrc⟩ := exists_hasDerivAt_eq_slope R D hab
    (fun x _ => (hr x).continuousAt.continuousWithinAt) (fun x _ => hr x)
  obtain ⟨d, hd', hdc⟩ := exists_hasDerivAt_eq_slope D
    (fun x => -(x-a) * deriv (deriv davisH) x / 2) hc.1
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have he : R b = -(d-a) * deriv (deriv davisH) d / 2 * (c-a) * (b-a) := by
    rw [eq_div_iff (sub_pos.mpr hab).ne', show R a = 0 by simp [R], sub_zero] at hrc
    rw [eq_div_iff (sub_pos.mpr hc.1).ne', show D a = 0 by simp [D], sub_zero] at hdc
    rw [hdc, hrc]
  change |R b| ≤ _
  rw [he, abs_mul, abs_mul, abs_div, abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hd'.1),
    abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hab), abs_of_pos (by norm_num : (0:ℝ)<2)]
  have du := sub_le_sub_right (hd'.2.trans hc.2).le a
  calc
    _ ≤ (b-a) * M / 2 * (b-a) * (b-a) := by
      have hh := hM d ⟨hd'.1.le, (hd'.2.trans hc.2).le⟩
      have hda := sub_pos.mpr hd'.1
      have hca := sub_pos.mpr hc.1
      have hba := sub_pos.mpr hab
      have hc' := sub_le_sub_right hc.2.le a
      gcongr
      exact div_nonneg (mul_nonneg hba.le ((abs_nonneg _).trans hh)) (by norm_num)
    _ = _ := by ring

private theorem davis_initial {t M : ℝ} (ht : 0 < t)
    (hM : ∀ x ∈ Icc 0 t, |deriv (deriv davisH) x| ≤ M) :
    |davisPhi t - t * davisH t| ≤ (M+1) * t^3 / 2 := by
  have he := davis_trapezoid ht hM
  rw [davisPhi_zero, davisH_zero, sub_zero, sub_zero] at he
  have hp : davisPhi t ≤ t := by
    rw [← davisH_integral]
    have hb := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.le (continuous_davisH.intervalIntegrable 0 t)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 t)
      (fun x hx => sub_le_self 1 (mul_nonneg hx.1 (davisPhi_nonneg hx.1)))
    simpa using hb
  calc
    _ = |(davisPhi t - t/2 * (1 + davisH t)) + t^2/2 * davisPhi t| := by
      unfold davisH
      congr 1
      ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (mul_nonneg (by positivity) (davisPhi_pos ht).le)]
      linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ t^2/2 by positivity)]

private theorem davis_step {a b t A B : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hu : a * t ≤ 1) (hab : b = a + 2*t)
    (hrec : (1+b*t) * B = 2*t + (1-a*t)*A) :
    |B - davisPhi b| ≤ |A - davisPhi a| +
      |davisPhi b - davisPhi a - (b-a)/2 * (davisH a + davisH b)| := by
  have hh : 0 ≤ b := by linarith
  have he : (1+b*t) * (B - davisPhi b) =
      (1-a*t) * (A - davisPhi a) -
        (davisPhi b - davisPhi a - (b-a)/2 * (davisH a + davisH b)) := by
    unfold davisH
    rw [mul_sub, hrec, hab]
    ring
  apply le_trans (b := |(1+b*t) * (B - davisPhi b)|)
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 1+b*t)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
  exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _)
    (sub_le_self 1 (mul_nonneg ha ht.le))) _

private theorem davis_scaled_recurrence {m : ℕ} (hm : 0 < m) (s : ℕ) :
    (1+(((s:ℝ)+2)/√m) * (1/√m)) * (√m * heatQ m (s+2)) =
      2 * (1/√m) + (1-((s:ℝ)/√m) * (1/√m)) * (√m * heatQ m s) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsq := Real.sq_sqrt hm'.le
  rw [heatQ]
  field_simp
  ring_nf
  simp only [hsq]
  ring

private theorem davis_scaled_initial {m : ℕ} (hm : 0 < m) :
    (1 + (1/√m) * (1/√m)) * (√m * heatQ m 1) = 1/√m := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [heatQ]
  field_simp
  rw [Real.sq_sqrt hm'.le]

private theorem davis_scaled_bound {m : ℕ} (hm : 0 < m)
    {M D : ℝ} (hm0 : 0 ≤ M) (hM : ∀ x ∈ Icc 0 D, |deriv (deriv davisH) x| ≤ M)
    (s : ℕ) (hs : s ≤ m+2) (hy : (s:ℝ)/√m ≤ D) :
    |√m * heatQ m s - davisPhi (s/√m)| ≤ 4 * (M+1) * s * (1/√m)^3 := by
  let t : ℝ := 1/√m
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have ht : 0 < t := by unfold t; positivity
  induction s using Nat.twoStepInduction with
  | zero => simp [heatQ]
  | one =>
    rw [Nat.cast_one] at hy ⊢
    have hr : (1+t*t) * (√m * heatQ m 1 - davisPhi t) =
        -(davisPhi t - t * davisH t) := by
      rw [mul_sub, davis_scaled_initial hm]
      change t - _ = _
      unfold davisH
      ring
    have he := davis_initial ht (fun x hx => hM x ⟨hx.1, hx.2.trans hy⟩)
    calc
      _ ≤ |(1+t*t) * (√m * heatQ m 1 - davisPhi t)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1+t*t)]
        exact le_mul_of_one_le_left (abs_nonneg _) (by nlinarith)
      _ ≤ (M+1) * t^3 / 2 := by rw [hr, abs_neg]; exact he
      _ ≤ _ := by
        change _ ≤ 4 * (M+1) * 1 * t^3
        linarith [show 0 ≤ (M+1) * t^3 by positivity]
  | more s ih _ =>
    push_cast at hy ⊢
    have hab : ((s:ℝ)+2)/√m = s/√m + 2*t := by unfold t; ring
    have ha : 0 ≤ (s:ℝ)/√m := by positivity
    have hl : (s:ℝ)/√m < (s+2:ℝ)/√m := by linarith
    have hu : (s:ℝ)/√m * t ≤ 1 := by
      unfold t
      rw [div_mul_div_comm, ← sq, Real.sq_sqrt hm'.le, mul_one, div_le_iff₀ hm', one_mul]
      exact_mod_cast (show s ≤ m by omega)
    have hstep := davis_step ht ha hu hab (davis_scaled_recurrence hm s)
    have htrap := davis_trapezoid hl (fun x hx =>
      hM x ⟨ha.trans hx.1, hx.2.trans hy⟩)
    rw [show (s+2:ℝ)/√m - s/√m = 2*t by linarith] at htrap hstep
    have hb := ih (by omega) (hl.le.trans hy)
    refine hstep.trans ((add_le_add hb htrap).trans ?_)
    change 4*(M+1)*s*t^3 + M*(2*t)^3/2 ≤ 4*(M+1)*(s+2:ℝ)*t^3
    linarith [show 0 ≤ t^3 by positivity, show 0 ≤ M*t^3 by positivity]

/-- Simultaneous scaling estimates for the discrete signal and raw heat:
the constant is uniform on every fixed bounded range of scaled balances. -/
theorem davis_heat_scaling {D : ℝ} (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ m s : ℕ, 0 < m → s ≤ m+2 → (s:ℝ)/√m ≤ D →
      |√m * heatQ m s - davisPhi (s/√m)| ≤ C/m ∧
      |1 - s * heatQ m s - davisH (s/√m)| ≤ C/m := by
  have hc : Continuous (fun x => |deriv (deriv davisH) x|) :=
    continuous_iff_continuousAt.mpr fun x =>
      (analyticAt_davisH x).deriv.deriv.continuousAt.abs
  have hd : 0 < D := zero_lt_one.trans_le hD
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd.le) hc.continuousOn
  let M := |deriv (deriv davisH) x|
  have hm0 : 0 ≤ M := abs_nonneg _
  let K := 4 * (M+1)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨D * (K * D), by positivity, ?_⟩
  intro m s hm hs hy
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ha := davis_scaled_bound hm hm0 (fun y h => hmax h) s hs hy
  have hb : |√m * heatQ m s - davisPhi (s/√m)| ≤ K * D / m := by
    refine ha.trans ?_
    calc
      _ = K * ((s:ℝ)/√m) / m := by
        unfold K
        field_simp
        rw [Real.sq_sqrt hm'.le]
      _ ≤ _ := by gcongr
  constructor
  · exact hb.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) hD) hm'.le)
  · have he : 1 - s * heatQ m s - davisH (s/√m) =
        -((s:ℝ)/√m) * (√m * heatQ m s - davisPhi (s/√m)) := by
      unfold davisH
      field_simp
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)/√m), mul_div_assoc]
    exact mul_le_mul hy hb (abs_nonneg _) hd.le

end ThresholdHC.SharpConstants
end

/-! # Reduction of the uniform score approximation to a residual estimate -/

noncomputable section
open Real

namespace ThresholdHC.SharpConstants

def heatApprox (n s : ℕ) := √(n+1:ℝ) * davisG (s / √(n+1:ℝ))

def heatBarrier (n s : ℕ) := 3 * (s / √(n+1:ℝ)) - (s / √(n+1:ℝ))^2

def heatResidual (F : ℕ → ℕ → ℝ) (n s : ℕ) :=
  heatArrival n (s+1) * F (n+1) (s+1) -
    (heatMass n s * F n s + heatMass n (s+2) * F n (s+2))/2

theorem heatBarrier_bounds (n s : ℕ) (hs : s ≤ n) (hp : 0 < heatMass n s) :
    0 ≤ heatBarrier n s ∧ heatBarrier n s ≤ 9/4 := by
  have ht := heatMass_support n s (by omega) hp
  have hu : (s:ℝ)/√(n+1:ℝ) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity), Real.sqrt_nonneg (n+1:ℝ)]
  have hl : 0 ≤ (s:ℝ)/√(n+1:ℝ) := by positivity
  unfold heatBarrier
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ((s:ℝ)/√(n+1:ℝ)-3/2)]

theorem heatResidual_affine (F G : ℕ → ℕ → ℝ) (K A : ℝ) (n s : ℕ) :
    heatResidual (fun i j => F i j + (K + A * G i j)) n s =
      heatResidual F n s + A * heatResidual G n s := by
  have he : heatArrival n (s+1) = (heatMass n s + heatMass n (s+2))/2 := rfl
  unfold heatResidual
  rw [he]
  ring

/-- All finitely many early rows and all ties can be covered by one
constant. The barrier is nonnegative and bounded on the surviving lattice. -/
theorem heatScore_approx_of_residual
    (hr : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n, 0 < heatMass (n+1) (s+1) →
      |heatResidual heatApprox n s| ≤ A * heatResidual heatBarrier n s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n → s % 2 = n % 2 → 0 < heatMass n s →
      |heatScore n s - heatApprox n s| ≤ C := by
  obtain ⟨A, hA, N, hr⟩ := hr
  let S := Finset.range (N+1)
  let K := 1 + ∑ i ∈ S, ∑ j ∈ S, |heatScore i j - heatApprox i j|
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hearly : ∀ i ≤ N, ∀ j ≤ i, |heatScore i j - heatApprox i j| ≤ K := by
    intro i hi j hj
    have hi' : i ∈ S := Finset.mem_range.mpr (by omega)
    have hj' : j ∈ S := Finset.mem_range.mpr (by omega)
    unfold K
    refine le_trans ?_ (le_add_of_nonneg_left (by norm_num))
    exact (Finset.single_le_sum (f := fun k => |heatScore i k - heatApprox i k|)
      (fun _ _ => abs_nonneg _) hj').trans
        (Finset.single_le_sum (f := fun l => ∑ k ∈ S, |heatScore l k - heatApprox l k|)
          (by intros; positivity) hi')
  let L : ℕ → ℕ → ℝ := fun i j => heatApprox i j + (-K + -A * heatBarrier i j)
  let U : ℕ → ℕ → ℝ := fun i j => heatApprox i j + (K + A * heatBarrier i j)
  have base : ∀ s ≤ N, s % 2 = N % 2 → 0 < heatMass N s →
      L N s ≤ heatScore N s ∧ heatScore N s ≤ U N s := by
    intro s hs _ hp
    obtain ⟨hl,hu⟩ := abs_le.mp (hearly N le_rfl s hs)
    have hb := mul_nonneg hA.le (heatBarrier_bounds N s hs hp).1
    unfold L U
    constructor <;> linarith
  have tie : ∀ n ≥ N, 0 = n % 2 → L n 0 ≤ heatReset n ∧ heatReset n ≤ U n 0 := by
    intro n _ hn
    obtain ⟨hl,hu⟩ := abs_le.mp (heatReset_approx n hn)
    simp only [L, U, heatApprox, heatBarrier, Nat.cast_zero, zero_div, davisG_zero]
    constructor <;> linarith
  have step : ∀ n ≥ N, ∀ s ≤ n, s % 2 = n % 2 → 0 < heatMass (n+1) (s+1) →
      heatResidual L n s ≤ 0 ∧ 0 ≤ heatResidual U n s := by
    intro n hn s hs _ hp
    obtain ⟨hl,hu⟩ := abs_le.mp (hr n hn s hs hp)
    rw [heatResidual_affine heatApprox heatBarrier (-K) (-A),
      heatResidual_affine heatApprox heatBarrier K A]
    constructor <;> linarith
  refine ⟨K + A*(9/4), by linarith, ?_⟩
  intro n s hs hpar hp
  rcases le_total n N with hn | hn
  · exact (hearly n hn s hs).trans (by linarith)
  obtain ⟨hl,hu⟩ := heatScore_comparison L U N base tie (fun i hi j hj hp' h =>
    ⟨sub_nonpos.mp (step i hi j hj hp' h).1, sub_nonneg.mp (step i hi j hj hp' h).2⟩)
    n hn s hs hpar hp
  have hb := mul_le_mul_of_nonneg_left (heatBarrier_bounds n s hs hp).2 hA.le
  unfold L at hl
  unfold U at hu
  rw [abs_le]
  constructor <;> linarith

end ThresholdHC.SharpConstants
end

/-!
# Location of surviving states and natural exits

Compactness gives a quantitative inverse estimate for the simple zero of the
profile. Applying the uniform error bound to the inner and outer parents
gives the exit inequality of §5, with a remainder of order one lattice step.
-/

noncomputable section

open Set Real

namespace ThresholdHC.SharpConstants

theorem davisH_inverse_bound {D : ℝ} (hd : 0 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ Icc 0 D, |y-davisAlpha| ≤ K * |davisH y| := by
  let f (y : ℝ) := |(dslope davisH davisAlpha y)⁻¹|
  have hc : ContinuousOn f (Icc 0 D) := by
    intro y hy
    exact ((((analyticAt_davisH y).dslope _).continuousAt.inv₀
      (davisH_dslope_ne hy.1)).abs).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hd) hc
  refine ⟨f x, abs_pos.mpr (inv_ne_zero (davisH_dslope_ne hx.1)), ?_⟩
  intro y hy
  have he := sub_smul_dslope davisH davisAlpha y
  rw [davisH_alpha, sub_zero, smul_eq_mul] at he
  refine le_trans (b := f y * |davisH y|) ?_ (mul_le_mul_of_nonneg_right (hmax hy) (abs_nonneg _))
  unfold f
  rw [← abs_mul, ← he, mul_left_comm, inv_mul_cancel₀ (davisH_dslope_ne hy.1), mul_one]

/-- At every state in the indicated central range the sign of the raw table
locates the scaled coordinate to within a common error of order 1/(n+1). -/
theorem heatRaw_davis_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n s : ℕ, s ≤ n+2 → (s:ℝ)/√(n+1:ℝ) ≤ 5 →
      (0 < heatRaw n s → (s:ℝ)/√(n+1:ℝ) - davisAlpha ≤ K/(n+1:ℝ)) ∧
      (heatRaw n s < 0 → davisAlpha - (s:ℝ)/√(n+1:ℝ) ≤ K/(n+1:ℝ)) := by
  obtain ⟨K, hk, hi⟩ := davisH_inverse_bound (D := 5) (by norm_num)
  obtain ⟨C, hc, he⟩ := davis_heat_scaling (D := 5) (by norm_num)
  refine ⟨K*C, by positivity, ?_⟩
  intro n s hs hy
  have hsc := he (n+1) s (by omega) (by omega) (by push_cast; exact hy)
  push_cast at hsc
  have hys := hsc.2
  let y := (s:ℝ) / √(n+1:ℝ)
  have hy0 : 0 ≤ y := by unfold y; positivity
  have hloc := hi y ⟨hy0,hy⟩
  rw [abs_le] at hys
  have hm : 0 < (n:ℝ)+1 := by positivity
  constructor
  · intro h
    rw [heatRaw, div_pos_iff_of_pos_right hm] at h
    rcases le_or_gt y davisAlpha with ha | ha
    · exact (sub_nonpos.mpr ha).trans (by positivity)
    rw [abs_of_pos (sub_pos.mpr ha), abs_of_neg (davisH_neg ha)] at hloc
    rw [mul_div_assoc]
    exact hloc.trans (mul_le_mul_of_nonneg_left (by unfold y; linarith) hk.le)
  · intro h
    rw [heatRaw, div_lt_iff₀ hm, zero_mul] at h
    rcases le_or_gt davisAlpha y with ha | ha
    · exact (sub_nonpos.mpr ha).trans (by positivity)
    rw [abs_of_neg (sub_neg.mpr ha), neg_sub, abs_of_pos (davisH_pos hy0 ha)] at hloc
    rw [mul_div_assoc]
    exact hloc.trans (mul_le_mul_of_nonneg_left (by unfold y; linarith) hk.le)

private theorem heatRaw_scaled_le_three (n s : ℕ) (hs : s ≤ n+2) (h : 0 < heatRaw n s) :
    (s:ℝ) / √(n+1:ℝ) ≤ 3 := by
  have hb := heatMass_support n s hs (lt_of_lt_of_le h (le_max_right _ _))
  rw [div_le_iff₀ (by positivity)]
  have he := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hp := sqrt_nonneg ((n:ℝ)+1)
  nlinarith

theorem heatMass_davis_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n s : ℕ, s ≤ n+2 → 0 < heatMass n s →
      (s:ℝ) / √(n+1:ℝ) ≤ davisAlpha + K / (n+1:ℝ) := by
  obtain ⟨K, hk, he⟩ := heatRaw_davis_bound
  refine ⟨K, hk, ?_⟩
  intro n s hs hp
  have h : 0 < heatRaw n s := by simpa [heatMass] using hp
  have hh := (he n s hs ((heatRaw_scaled_le_three n s hs h).trans (by norm_num))).1 h
  linarith

/-- Natural stops at depth n+1 are within one lattice step plus a vanishing
error of the optimal boundary. -/
theorem heatExit_davis_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ n s : ℕ, s ≤ n+1 → heatMass (n+1) s < heatArrival n s →
      |(s:ℝ) - davisAlpha * √(n+1:ℝ)| ≤ 1 + K / √(n+1:ℝ) := by
  obtain ⟨K, hk, he⟩ := heatRaw_davis_bound
  refine ⟨K, hk, ?_⟩
  intro n s hs hx
  cases s with
  | zero => simp at hx
  | succ s =>
    obtain ⟨hl, hr⟩ := heatExit_parents n s (by omega) hx
    have hu := heatRaw_scaled_le_three n s (by omega) hl
    have hp : 0 < √(n+1:ℝ) := by positivity
    have hsq := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
    have h1 : 1 ≤ √(n+1:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hv : ((s+2:ℕ):ℝ) / √(n+1:ℝ) ≤ 5 := by
      push_cast
      rw [div_le_iff₀ hp] at hu ⊢
      linarith
    have ha := (he n s (by omega) (hu.trans (by norm_num))).1 hl
    have hb := (he n (s+2) (by omega) hv).2 hr
    have ha' := mul_le_mul_of_nonneg_right ha hp.le
    have hb' := mul_le_mul_of_nonneg_right hb hp.le
    have hf : K / (n+1:ℝ) * √(n+1:ℝ) = K / √(n+1:ℝ) := by
      field_simp
      rw [hsq]
    rw [sub_mul, div_mul_cancel₀ _ hp.ne', hf] at ha' hb'
    push_cast at hb' ⊢
    rw [abs_le]
    constructor <;> linarith

end ThresholdHC.SharpConstants
end

/-!
Extending the compact Davis approximation to a bound at every balance.
The recursion is a convex combination with a decreasing target 1/(s+1).
Above the compact window, the target cannot increase the maximum.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real Filter
open scoped Topology

theorem heatQ_envelope :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 0 < n → s ≤ n →
      √n * heatQ n s ≤ 1 / davisAlpha + C / n := by
  obtain ⟨C,hC,h⟩ := davis_heat_scaling (show (1:ℝ) ≤ 4 by norm_num)
  refine ⟨C, hC, fun n s hn hs => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
  have hc (j : ℕ) (hj : j ≤ n) (hw : (j:ℝ) / √n ≤ 4) :
      √n * heatQ n j ≤ 1 / davisAlpha + C / n :=
    by linarith [(le_abs_self _).trans (h n j hn (by omega) hw).1,
      davisPhi_le_max (j/√n)]
  induction s using Nat.twoStepInduction with
  | zero => exact hc _ hs (by simp)
  | one =>
    apply hc _ hs
    rw [div_le_iff₀ (by positivity : 0 < √n)]
    norm_num
    linarith
  | more s ih _ =>
    by_cases hw : ((s+2:ℕ):ℝ) / √n ≤ 4
    · exact hc _ hs hw
    push Not at hw
    rw [lt_div_iff₀ (by positivity : 0 < √n)] at hw
    push_cast at hw
    have hu : √n * davisAlpha ≤ (s:ℝ) + 1 := by
      nlinarith [davisAlpha_bounds.2]
    have hα := davisAlpha_pos
    have h₁ : √n ≤ (s+1:ℝ) * (1/davisAlpha + C/n) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (show 0 ≤ C/n by positivity)) (by positivity : (0:ℝ) ≤ s+1))
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hα]
      exact hu
    have h₂ := mul_le_mul_of_nonneg_left (ih (by omega))
      (show 0 ≤ (n:ℝ)-s by exact sub_nonneg.mpr (by exact_mod_cast (show s ≤ n by omega)))
    rw [heatQ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [h₁, h₂]

theorem uniform_envelope_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ n, (n+1 : ℝ) * heatQ n s ≤
      (1 / davisAlpha + ε) * √n := by
  obtain ⟨C,hC,h⟩ := heatQ_envelope
  have lim : Tendsto (fun n : ℕ => (1 + 1/(n:ℝ)) * (1/davisAlpha + C/n)) atTop
      (𝓝 (1/davisAlpha)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).const_add 1).mul
      (((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop).const_add
        (1 / davisAlpha))
  filter_upwards [eventually_gt_atTop (0 : ℕ), lim.eventually
    (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hlim
  intro s hs
  have hpos : 0 < (n : ℝ) := by positivity
  calc
    _ = (1 + 1/(n:ℝ)) * (√n * heatQ n s) * √n := by
      rw [show (1 + 1/(n:ℝ)) * (√n * heatQ n s) * √n =
        (1 + 1/(n:ℝ)) * (√n ^ 2) * heatQ n s by ring, Real.sq_sqrt hpos.le]
      field_simp
    _ ≤ (1 + 1/(n:ℝ)) * (1/davisAlpha + C/n) * √n := by
      gcongr
      exact h n s hn hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hlim) (by positivity)

end ThresholdHC.SharpConstants
end

/-!
# The two-parent residual

Use the sum and the difference of the raw parent masses. The error estimates
multiply by the arrival mass before comparing with the differential operator.
Consequently no lower bound on that mass is needed.
-/

noncomputable section

open Real Set

namespace ThresholdHC.SharpConstants

/-- Uniform local error for a test function and a pair of approximate heat weights. -/
theorem davis_residual_error (κ : ℝ) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, 0 ≤ x → AnalyticAt ℝ G x) {K : ℝ} (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ y t a b : ℝ, t ≤ y → y ≤ 3 → 0 < t → t ≤ 1/2 →
      0 ≤ a → 0 ≤ b → (a+b)/2 ≤ 1 →
      |(a+b)/2 - davisH y| ≤ K*t →
      |(a-b)/2 + t * deriv davisH y| ≤ K*t^2 →
      |((a+b)/2 * G y - (a*davisParent κ G y (-t) + b*davisParent κ G y t)/2)
        - t^2 * davisL κ G y| ≤ B*t^3 := by
  obtain ⟨M, hm, he⟩ := davisParent_taylor κ hG
  let J (x : ℝ) := deriv (deriv G) x + x * deriv G x - κ * G x
  let f (x : ℝ) := |J x|/2 + |deriv G x|
  have hc : ContinuousOn f (Icc 0 3) := by
    intro x hx
    have hg := hG x hx.1
    have hj : ContinuousAt J x := ((hg.deriv.deriv.continuousAt.add
      (continuousAt_id.mul hg.deriv.continuousAt)).sub (continuousAt_const.mul hg.continuousAt))
    exact ((hj.abs.div_const 2).add hg.deriv.continuousAt.abs).continuousWithinAt
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  have hf : 0 ≤ f x := by unfold f; positivity
  refine ⟨M + K * f x, by positivity, ?_⟩
  intro y t a b hy hu ht ht' ha hb hw h1 h2
  have hy0 := ht.le.trans hy
  let E (z : ℝ) := davisParent κ G y z - (G y + z * deriv G y + z^2/2 * J y)
  have hl : |E (-t)| ≤ M*t^3 := by
    have h := he y (-t) hy0 hu (by simpa [abs_of_pos ht] using ht') (by linarith)
    simpa [E, J, abs_of_pos ht] using h
  have hr : |E t| ≤ M*t^3 := by
    simpa [E, J, abs_of_pos ht] using he y t hy0 hu (by simpa [abs_of_pos ht] using ht') (by linarith)
  have hrem : |-(a * E (-t) + b * E t)/2| ≤ M * t^3 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hwl := mul_le_mul_of_nonneg_left hl ha
    have hwr := mul_le_mul_of_nonneg_left hr hb
    linarith [mul_le_mul_of_nonneg_right hw (show 0 ≤ M*t^3 by positivity)]
  have hid :
      ((a+b)/2 * G y - (a*davisParent κ G y (-t) + b*davisParent κ G y t)/2)
        - t^2 * davisL κ G y =
      -(a * E (-t) + b * E t)/2 +
        (t * ((a-b)/2 + t * deriv davisH y) * deriv G y -
          t^2 * ((a+b)/2 - davisH y) * J y / 2) := by
    unfold E J davisL
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ((add_le_add hrem (abs_sub _ _)).trans ?_)
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos ht, abs_pow,
    abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hu1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg t)) (abs_nonneg (J y))
  have hu2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 ht.le) (abs_nonneg (deriv G y))
  have hu3 := mul_le_mul_of_nonneg_left
    (show f y ≤ f x from hx ⟨hy0,hu⟩) (show 0 ≤ K*t^3 by positivity)
  unfold f at hu3 ⊢
  linarith only [hu1, hu2, hu3]

private theorem davis_difference_estimate {C t y a b q : ℝ}
    (hc : 0 < C) (ht : 0 < t) (ht' : t ≤ 1/2) (hy : 0 ≤ y) (hu : y ≤ 3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : (a+b)/2 ≤ 1)
    (he : (1-t^2)*((a-b)/2) = t*(y*((a+b)/2) + q))
    (h1 : |(a+b)/2 - davisH y| ≤ C*t^2) (h2 : |q - davisPhi y| ≤ C*t^2) :
    |(a+b)/2 - davisH y| ≤ (1+4*C)*t ∧
    |(a-b)/2 + t * deriv davisH y| ≤ (1+4*C)*t^2 := by
  have ht1 : t ≤ 1 := by linarith
  have hct := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le ht1 (by decide : (2:ℕ) ≠ 0)) hc.le
  constructor
  · exact h1.trans (by nlinarith)
  have he' : (a-b)/2 + t * deriv davisH y =
      t^2*((a-b)/2) + t * (y * ((a+b)/2 - davisH y) + (q - davisPhi y)) := by
    rw [(davisH_hasDerivAt y).deriv]
    linarith only [he]
  have hd : |(a-b)/2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [he']
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_pow, abs_of_pos ht]
  have h3 := abs_add_le (y * ((a+b)/2 - davisH y)) (q - davisPhi y)
  rw [abs_mul, abs_of_nonneg hy] at h3
  have h4 := h3.trans (add_le_add (mul_le_mul hu (h1.trans hct) (abs_nonneg _) (by norm_num))
    (h2.trans hct))
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg t), mul_le_mul_of_nonneg_left h4 ht.le]

/-- Comparison with the limiting differential operator, with the normalization
by the heat mass included on the left. -/
theorem davis_interior_residual (κ : ℝ) {G : ℝ → ℝ}
    (hG : ∀ x : ℝ, 0 ≤ x → AnalyticAt ℝ G x) :
    ∃ B : ℝ, 0 < B ∧ ∀ n s : ℕ, 2 ≤ n → s ≤ n → 0 < heatMass (n+1) (s+1) →
      0 ≤ heatRaw n (s+2) →
      let m := (n+2:ℝ)
      let y := (s+1:ℝ) / √m
      let t := 1 / √m
      |m * (heatArrival n (s+1) * G y -
        (heatMass n s * davisParent κ G y (-t) + heatMass n (s+2) * davisParent κ G y t)/2)
        - t^2 * davisL κ G y| ≤ B*t^3 := by
  obtain ⟨C, hc, hsc⟩ := davis_heat_scaling (D := 3) (by norm_num)
  obtain ⟨B,hB,he⟩ := davis_residual_error κ hG (K := 1+4*C) (by positivity)
  refine ⟨B,hB,?_⟩
  intro n s hn hs hp hr m y t
  let a := m * heatMass n s
  let b := m * heatMass n (s+2)
  let q := √m * heatQ (n+2) (s+1)
  have hm : 4 ≤ m := by unfold m; exact_mod_cast (show 4 ≤ n+2 by omega)
  have hm0 : 0 < m := by linarith
  have ha : 0 ≤ a := mul_nonneg hm0.le (heatMass_nonneg _ _)
  have hb : 0 ≤ b := mul_nonneg hm0.le (heatMass_nonneg _ _)
  have hsq := sq_sqrt hm0.le
  have hrt := sqrt_pos.mpr hm0
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    have hu : 2 ≤ √m := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hu
  have hy : t ≤ y := div_le_div_of_nonneg_right (by simp) hrt.le
  have hu : y ≤ 3 := by
    have hw := heatMass_support (n+1) (s+1) (by omega) hp
    push_cast at hw
    unfold y
    rw [div_le_iff₀ hrt]
    unfold m at hsq hrt ⊢
    nlinarith
  have hl : 0 < heatRaw n s := by
    by_contra! h
    exact (heatRaw_outward n s (by omega) h).not_ge hr
  have he1 : (a+b)/2 = m * heatRaw (n+1) (s+1) := by
    unfold a b heatMass
    rw [max_eq_right hl.le, max_eq_right hr, heatRaw_parents]
    ring
  have he2 : (a+b)/2 = 1 - (s+1:ℝ)*heatQ (n+2) (s+1) := by
    rw [he1, heatRaw]
    push_cast
    rw [show (n:ℝ)+1+1 = m by unfold m; ring]
    exact mul_div_cancel₀ _ hm0.ne'
  have hw : (a+b)/2 ≤ 1 := by
    rw [he2]
    exact sub_le_self _ (mul_nonneg (by positivity) (heatQ_nonneg _ _ (by omega)))
  have he3 : (1-t^2)*((a-b)/2) = t*(y*((a+b)/2) + q) := by
    calc
      _ = (n+1:ℝ)*(heatRaw n s - heatRaw n (s+2))/2 := by
        unfold a b heatMass t
        rw [max_eq_right hl.le, max_eq_right hr, div_pow, one_pow, hsq]
        field_simp
        unfold m
        ring
      _ = _ := by
        rw [heatRaw_difference, he1]
        unfold t y q
        field_simp
        rw [hsq]
        ring
  have hsc' := hsc (n+2) (s+1) (by omega) (by omega) (by push_cast; exact hu)
  push_cast at hsc'
  have ht2 : C*t^2 = C/m := by
    unfold t
    rw [div_pow, one_pow, hsq, mul_one_div]
  obtain ⟨h1,h2⟩ := davis_difference_estimate (q := q) hc ht ht' (ht.le.trans hy) hu ha hb hw
    he3 (by rw [he2, ht2]; exact hsc'.2) (by rw [ht2]; exact hsc'.1)
  have he' := he y t a b hy hu ht ht' ha hb hw h1 h2
  have harr : heatArrival n (s+1) = (heatMass n s + heatMass n (s+2))/2 := rfl
  rw [harr]
  unfold a b at he'
  convert he' using 2
  ring

end ThresholdHC.SharpConstants
end

/-! # The single-parent residual and the score paid at a natural exit

The first derivative of the extended score profile vanishes at the
boundary. Two divided differences give a uniform quadratic bound. -/

noncomputable section
open Real Set

namespace ThresholdHC.SharpConstants

theorem heatProfile_quadratic :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Icc (0:ℝ) 3,
      |davisG z - davisBeta| ≤ M * (z-davisAlpha)^2 := by
  let f := dslope (dslope davisG davisAlpha) davisAlpha
  have hc : ContinuousOn (fun z => |f z|) (Icc 0 3) := by
    intro z hz
    exact ((((analyticAt_davisG hz.1).dslope _).dslope _).continuousAt.abs).continuousWithinAt
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc
  refine ⟨|f x| + 1, by positivity, ?_⟩
  intro z hz
  have h₁ := sub_smul_dslope davisG davisAlpha z
  have h₂ := sub_smul_dslope (dslope davisG davisAlpha) davisAlpha z
  simp only [smul_eq_mul, dslope_same, davisG_deriv_alpha.deriv, sub_zero, davisG_alpha] at h₁ h₂
  have he : davisG z - davisBeta = f z * (z-davisAlpha)^2 := by
    rw [← h₁, ← h₂]
    unfold f
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (z-davisAlpha))]
  exact mul_le_mul_of_nonneg_right ((hmax hz).trans (by simp)) (sq_nonneg _)

private theorem profile_scale {M : ℝ}
    (hm : ∀ z ∈ Icc (0:ℝ) 3, |davisG z - davisBeta| ≤ M * (z-davisAlpha)^2)
    (hp : 0 < M) {r z D : ℝ} (hr : 0 < r) (hz : z/r ∈ Icc (0:ℝ) 3)
    (hd : |z-davisAlpha*r| ≤ D) :
    |r * davisG (z/r) - davisBeta*r| * r ≤ M*D^2 := by
  rw [mul_comm davisBeta, ← mul_sub, abs_mul, abs_of_pos hr]
  calc
    _ ≤ r * (M * (z/r-davisAlpha)^2) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm _ hz) hr.le) hr.le
    _ = M * |z-davisAlpha*r|^2 := by rw [sq_abs]; field_simp
    _ ≤ _ := by gcongr

private theorem barrier_gain {r t x y : ℝ}
    (hr : 4 ≤ r) (ht : r ≤ t) (hs : t^2 = r^2+1)
    (he : y*t=x*r+1) (hx : x ≤ 7/5) (hy : y ≤ 7/5) :
    1 ≤ 20 * ((3*y-y^2) - (3*x-x^2)) * r := by
  have ht' : t ≤ 2*r := by nlinarith
  have hd : t-r ≤ 1/4 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t+r-4 by linarith)]
  have hu : 1/2 ≤ (y-x)*t := by
    nlinarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr ht)]
  have hxy : 0 ≤ y-x := by nlinarith
  have hg : 1/4 ≤ (y-x)*r := by nlinarith [mul_le_mul_of_nonneg_left ht' hxy]
  linarith [mul_nonneg (show 0 ≤ 3-y-x-1/5 by linarith)
    (show 0 ≤ (y-x)*r by linarith)]

private theorem profile_step {M : ℝ}
    (hm : ∀ z ∈ Icc (0:ℝ) 3, |davisG z - davisBeta| ≤ M * (z-davisAlpha)^2)
    (hp : 0 < M) {r t s D : ℝ} (hd : 4 ≤ D)
    (hr : 20*D ≤ r) (ht : r ≤ t) (hs : t^2 = r^2+1)
    (hs0 : 0 ≤ s) (he : |s+1-davisAlpha*r| ≤ D-3) :
    |t * davisG ((s+1)/t) - r * davisG (s/r)| ≤
      (20 * (2*M*D^2+davisBeta)) *
      ((3*((s+1)/t)-((s+1)/t)^2) - (3*(s/r)-(s/r)^2)) := by
  have hr' : 4 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : t ≤ r+1 := by nlinarith
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have ha := davisAlpha_pos
  have ha' := davisAlpha_bounds.2
  have hb := davisBeta_pos
  have hx : s/r ≤ 7/5 := by
    rw [div_le_iff₀ hr0]
    nlinarith
  have hy : (s+1)/t ≤ 7/5 := by
    rw [div_le_iff₀ ht0]
    nlinarith
  have hd₁ : |s-davisAlpha*r| ≤ D := by rw [abs_le]; constructor <;> linarith
  have hd₂ : |s+1-davisAlpha*t| ≤ D := by
    rw [abs_le]
    constructor <;> nlinarith
  have h₁ := profile_scale hm hp hr0 ⟨by positivity, hx.trans (by norm_num)⟩ hd₁
  have h₂ := profile_scale hm hp ht0 ⟨by positivity, hy.trans (by norm_num)⟩ hd₂
  have h₃ := barrier_gain hr' ht hs (x := s/r) (y := (s+1)/t)
    (by rw [div_mul_cancel₀ _ ht0.ne', div_mul_cancel₀ _ hr0.ne']) hx hy
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 2*M*D^2+davisBeta by positivity)
  have h₅ := (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans h₂
  rw [← abs_of_pos hr0] at h₁ h₅
  rw [← abs_mul, abs_le] at h₁ h₅
  simp only [abs_of_pos hr0] at h₁ h₅
  have h₆ : 0 ≤ davisBeta * ((t-r)*r) :=
    mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr ht) hr0.le)
  have h₇ : davisBeta * ((t-r)*r) ≤ davisBeta :=
    mul_le_of_le_one_right hb.le (by nlinarith)
  apply le_of_mul_le_mul_right _ hr0
  rw [← abs_of_pos hr0, ← abs_mul, abs_le]
  simp only [abs_of_pos hr0]
  constructor <;> linarith

theorem heatResidual_one_parent (F : ℕ → ℕ → ℝ) (n s : ℕ)
    (h : heatRaw n (s+2) < 0) :
    heatResidual F n s = heatArrival n (s+1) * (F (n+1) (s+1) - F n s) := by
  have he : heatArrival n (s+1) = (heatMass n s + heatMass n (s+2))/2 := rfl
  rw [heatResidual, he, show heatMass n (s+2) = 0 from max_eq_left h.le]
  ring

theorem heatResidual_boundary :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n, 0 < heatMass (n+1) (s+1) →
      heatRaw n (s+2) < 0 → |heatResidual heatApprox n s| ≤ A * heatResidual heatBarrier n s := by
  obtain ⟨M, hp, hm⟩ := heatProfile_quadratic
  obtain ⟨K, hk, hex⟩ := heatExit_davis_bound
  let D := K+4
  have hd : 4 ≤ D := by unfold D; linarith
  have hb := davisBeta_pos
  obtain ⟨N,hn⟩ := exists_nat_gt ((20*D)^2)
  refine ⟨20 * (2*M*D^2+davisBeta), by positivity, N, ?_⟩
  intro n hn' s hs h hraw
  have hpos := h.trans_le (heatMass_le_arrival _ _)
  have he : heatMass (n+1) (s+1) < heatArrival n (s+1) := by
    have hc : 0 < heatRaw (n+1) (s+1) := by simpa [heatMass] using h
    rw [heatMass, max_eq_right hc.le, heatRaw_parents]
    change _ < (heatMass n s + heatMass n (s+2))/2
    linarith [show heatRaw n s ≤ heatMass n s from le_max_right _ _,
      heatMass_nonneg n (s+2)]
  have he' := hex n (s+1) (by omega) he
  have hr : 20 * D ≤ √(n+1:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    linarith [show (N:ℝ) ≤ n by exact_mod_cast hn']
  have ht : √(n+1:ℝ) ≤ √((n+1:ℕ)+1) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have hsq : √((n+1:ℕ)+1)^2 = √(n+1:ℝ)^2 + 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hD : |(s:ℝ)+1-davisAlpha * √(n+1:ℝ)| ≤ D-3 := by
    push_cast at he'
    refine he'.trans ?_
    have h₁ := div_le_self hk.le (show 1 ≤ √(n+1:ℝ) by linarith)
    unfold D
    linarith
  rw [heatResidual_one_parent _ _ _ hraw, heatResidual_one_parent _ _ _ hraw,
    abs_mul, abs_of_pos hpos, mul_left_comm (20 * _) (heatArrival _ _)]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  unfold heatApprox heatBarrier
  rw [Nat.cast_add s 1, Nat.cast_one]
  exact profile_step hm hp hd hr ht hsq (Nat.cast_nonneg _) hD

/-- Only the two-parent residual estimate remains as a hypothesis. -/
theorem heatScore_approx_of_interior
    (hi : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n, 0 < heatMass (n+1) (s+1) →
      0 ≤ heatRaw n (s+2) → |heatResidual heatApprox n s| ≤ A * heatResidual heatBarrier n s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n → s % 2 = n % 2 → 0 < heatMass n s →
      |heatScore n s - heatApprox n s| ≤ C := by
  obtain ⟨A, hA, N, hi⟩ := hi
  obtain ⟨B, hB, M, ho⟩ := heatResidual_boundary
  apply heatScore_approx_of_residual
  refine ⟨A+B, by positivity, max N M, ?_⟩
  intro n hn s hs hp
  rcases le_or_gt 0 (heatRaw n (s+2)) with h | h
  · have hh := hi n (le_trans (le_max_left _ _) hn) s hs hp h
    have hb := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hh) hA
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hb)
  have hh := ho n (le_trans (le_max_right _ _) hn) s hs hp h
  have hb := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hh) hB
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hb)

/-- At a natural exit, the score is inherited from the live inner parent.
The uniform approximation on survivors therefore gives the paid-score
asymptotic with the same absolute-error order. -/
theorem heatScore_exit_of_approx
    (ha : ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n → s % 2 = n % 2 → 0 < heatMass n s →
      |heatScore n s - heatApprox n s| ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n+1 → s % 2 = (n+1) % 2 →
      heatMass (n+1) s < heatArrival n s →
      |heatScore (n+1) s - davisBeta * √(n+1:ℝ)| ≤ C := by
  obtain ⟨C, hc, happrox⟩ := ha
  obtain ⟨K, hk, hex⟩ := heatExit_davis_bound
  obtain ⟨M, hp, hm⟩ := heatProfile_quadratic
  refine ⟨C+M*(K+2)^2, by positivity, ?_⟩
  intro n s hs hpar he
  cases s with
  | zero => simp at he
  | succ s =>
    have h₁ := (heatExit_parents n s (by omega) he).1
    have h₂ : 0 < heatMass n s := lt_of_lt_of_le h₁ (le_max_right _ _)
    have h₃ := happrox n s (by omega) (by omega) h₂
    have h₄ := hex n (s+1) hs he
    have hr : 1 ≤ √(n+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
    have hr' : 0 < √(n+1:ℝ) := by positivity
    have hs' : (s:ℝ)/√(n+1:ℝ) ≤ 3 := by
      rw [div_le_iff₀ hr']
      nlinarith [heatMass_support n s (by omega) h₂, Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]
    have hd : |(s:ℝ)-davisAlpha*√(n+1:ℝ)| ≤ K+2 := by
      push_cast at h₄
      obtain ⟨hl,hu⟩ := abs_le.mp h₄
      rw [abs_le]
      constructor <;> linarith [div_le_self hk.le hr]
    have h₅ := profile_scale hm hp hr' ⟨by positivity,hs'⟩ hd
    rw [heatScore_exit n s (by omega) he]
    exact (abs_sub_le _ (heatApprox n s) _).trans
      (add_le_add h₃ ((le_mul_of_one_le_right (abs_nonneg _) hr).trans h₅))

end ThresholdHC.SharpConstants
end

/-!
# Uniform score approximation on survivors and exits

Apply the local estimate to the analytic profile and the polynomial
barrier. Their leading terms vanish and are uniformly positive, respectively.
The change of scale of the score uses one power of the step size, so the
cubic remainder in the local estimate is sufficient.
-/

noncomputable section

open Real Set

namespace ThresholdHC.SharpConstants

private theorem davisParent_convert (κ : ℝ) (G : ℝ → ℝ) (n s : ℕ) :
    let m := (n+2:ℝ)
    let y := (s+1:ℝ) / √m
    let t := 1 / √m
    let w := 1 + κ * (√(n+1:ℝ)/√m - 1)
    davisParent κ G y (-t) = w * G (s/√(n+1:ℝ)) ∧
    davisParent κ G y t = w * G ((s+2:ℝ)/√(n+1:ℝ)) := by
  intro m y t w
  have hm : 0 < m := by unfold m; positivity
  have hr : √(1-t^2) = √(n+1:ℝ)/√m := by
    unfold t
    rw [div_pow, one_pow, sq_sqrt hm.le, ← sqrt_div (by positivity)]
    congr 1
    field_simp
    unfold m
    ring
  have hu : (y + -t)/(√(n+1:ℝ)/√m) = s/√(n+1:ℝ) := by
    unfold y t
    field_simp
    ring
  have hv : (y + t)/(√(n+1:ℝ)/√m) = (s+2:ℝ)/√(n+1:ℝ) := by
    unfold y t
    field_simp
    ring
  unfold davisParent
  rw [hr, show (-t)^2 = t^2 by ring, hr, hu, hv]
  exact ⟨rfl, rfl⟩

private theorem davis_score_error :
    ∃ B : ℝ, 0 < B ∧ ∀ n s : ℕ, 2 ≤ n → s ≤ n → 0 < heatMass (n+1) (s+1) →
      0 ≤ heatRaw n (s+2) →
      |(n+2:ℝ) * heatResidual heatApprox n s| ≤ B * (1/√(n+2:ℝ))^2 := by
  obtain ⟨B,hB,h⟩ := davis_interior_residual 1 (fun _ hx => analyticAt_davisG hx)
  refine ⟨B,hB,?_⟩
  intro n s hn hs hp hr
  let m := (n+2:ℝ)
  let t := 1 / √m
  have hm : 0 < m := by unfold m; positivity
  have hrt := sqrt_pos.mpr hm
  obtain ⟨hl,hu⟩ := davisParent_convert 1 davisG n s
  have he := h n s hn hs hp hr
  dsimp only at he hl hu
  rw [hl, hu, davisL_davisG (by positivity), mul_zero, sub_zero, one_mul,
    add_sub_cancel] at he
  have he' := mul_le_mul_of_nonneg_left he hrt.le
  rw [← abs_of_pos hrt, ← abs_mul, abs_of_pos hrt] at he'
  have hf : √m * (B * t^3) = B*t^2 := by unfold t; field_simp
  rw [hf] at he'
  refine le_trans (le_of_eq ?_) he'
  unfold heatResidual heatApprox
  push_cast
  rw [show (n:ℝ)+1+1 = m by unfold m; ring]
  congr 1
  change m * _ = √m * (m * (heatArrival n (s+1) * davisG ((s+1:ℝ) / √m) -
    (heatMass n s * (√(n+1:ℝ)/√m * davisG (s/√(n+1:ℝ))) +
      heatMass n (s+2) * (√(n+1:ℝ)/√m * davisG ((s+2:ℝ)/√(n+1:ℝ))))/2))
  field_simp

private theorem davis_barrier_error :
    ∃ B : ℝ, 0 < B ∧ ∀ n s : ℕ, 2 ≤ n → s ≤ n → 0 < heatMass (n+1) (s+1) →
      0 ≤ heatRaw n (s+2) →
      let m := (n+2:ℝ)
      let y := (s+1:ℝ) / √m
      let t := 1 / √m
      |m * heatResidual heatBarrier n s - t^2 * davisL 0 (fun z => 3*z-z^2) y| ≤ B*t^3 := by
  let P (z : ℝ) := 3*z-z^2
  obtain ⟨B,hB,h⟩ := davis_interior_residual 0 (G := P) (fun _ _ => by unfold P; fun_prop)
  refine ⟨B,hB,?_⟩
  intro n s hn hs hp hr m y t
  obtain ⟨hl,hu⟩ := davisParent_convert 0 P n s
  have he := h n s hn hs hp hr
  dsimp only at he hl hu
  rw [hl, hu, zero_mul, add_zero, one_mul, one_mul] at he
  unfold heatResidual heatBarrier
  push_cast
  rw [show (n:ℝ)+1+1 = m by unfold m; ring]
  exact he

/-- On all sufficiently late surviving two-parent states the absolute
score residual is dominated by a fixed multiple of the barrier residual. -/
theorem heatResidual_interior :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s ≤ n, 0 < heatMass (n+1) (s+1) →
      0 ≤ heatRaw n (s+2) → |heatResidual heatApprox n s| ≤ A * heatResidual heatBarrier n s := by
  obtain ⟨B,hb,hb'⟩ := davis_score_error
  obtain ⟨C,hc,hc'⟩ := davis_barrier_error
  obtain ⟨ε,hε,hmin⟩ := davisL_barrier_margin
  obtain ⟨K,hk,hk'⟩ := heatMass_davis_bound
  obtain ⟨N,hN⟩ := exists_nat_gt (max (K/ε) ((2*C/ε)^2))
  refine ⟨2*B/ε, by positivity, N+2, ?_⟩
  intro n hn s hs hp hr
  let m := (n+2:ℝ)
  let t := 1 / √m
  let y := (s+1:ℝ) / √m
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 < t := by unfold t; positivity
  have hn' : 2 ≤ n := by omega
  have hNm : (N:ℝ) ≤ m := by unfold m; exact_mod_cast (show N ≤ n+2 by omega)
  have he := hN.le.trans hNm
  have h1 := (max_le_iff.mp he).1
  have h2 := (max_le_iff.mp he).2
  have hu : y ≤ davisAlpha + ε := by
    have hu' := hk' (n+1) (s+1) (by omega) hp
    push_cast at hu'
    rw [show (n:ℝ)+1+1 = m by unfold m; ring] at hu'
    exact hu'.trans (add_le_add_right ((div_le_iff₀ hm).mpr
      (by linarith [(div_le_iff₀ hε).mp h1])) _)
  have hl := hmin y ⟨by unfold y; positivity,hu⟩
  have ht' : C*t ≤ ε/2 := by
    have hrt : 2*C/ε ≤ √m := Real.le_sqrt_of_sq_le h2
    unfold t
    rw [mul_one_div, div_le_iff₀ (sqrt_pos.mpr hm)]
    linarith [(div_le_iff₀ hε).mp hrt]
  have hw : ε/2 * t^2 ≤ m * heatResidual heatBarrier n s := by
    have hw' := hc' n s hn' hs hp hr
    change |m * heatResidual heatBarrier n s - t^2 * davisL 0 (fun z => 3*z-z^2) y| ≤ C*t^3 at hw'
    linarith only [(abs_le.mp hw').1, mul_le_mul_of_nonneg_left hl (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht' (sq_nonneg t)]
  apply le_of_mul_le_mul_left _ hm
  rw [← abs_of_pos hm, ← abs_mul, abs_of_pos hm, mul_left_comm m]
  refine (hb' n s hn' hs hp hr).trans ?_
  calc
    B * t^2 = (2*B/ε) * (ε/2 * t^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

/-- The uniform score approximation from §6, on the full physical lattice. -/
theorem heatScore_davis_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n → s % 2 = n % 2 → 0 < heatMass n s →
      |heatScore n s - heatApprox n s| ≤ C :=
  heatScore_approx_of_interior heatResidual_interior

/-- Every natural exit inherits the boundary profile up to a bounded error. -/
theorem heatScore_davis_exit :
    ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n+1 → s % 2 = (n+1) % 2 →
      heatMass (n+1) s < heatArrival n s →
      |heatScore (n+1) s - davisBeta * √(n+1:ℝ)| ≤ C :=
  heatScore_exit_of_approx heatScore_davis_approx

end ThresholdHC.SharpConstants
end
