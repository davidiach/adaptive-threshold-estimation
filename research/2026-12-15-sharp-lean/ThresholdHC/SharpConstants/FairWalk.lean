import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import ThresholdHC.SharpConstants.BoundaryScore
import ThresholdHC.SharpConstants.DavisFunction
import ThresholdHC.SharpConstants.HeatMoments
import ThresholdHC.SharpConstants.HeatWalk

/-!
# The local Gaussian posterior

Complete the square for the denominator and use Fubini to identify the
numerator as its primitive. The potential singularity of the numerator at
zero disappears when it is written as an integral over the signal parameter.
-/

noncomputable section

open MeasureTheory Set Real

namespace ThresholdHC.SharpConstants

private theorem davis_shifted_gaussian (y : ℝ) :
    (∫ z : ℝ, exp (-(z^2/2)) * exp (y*z)) = exp (y^2/2) * √(π/(1/2)) := by
  have he (z : ℝ) : exp (-(z^2/2)) * exp (y*z) =
      exp (y^2/2) * exp (-(1/2) * (z-y)^2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℝ => exp (-(1/2) * z^2)),
    integral_gaussian]

theorem davisGaussian_cosh (y : ℝ) :
    (∫ z in Ioi (0 : ℝ), exp (-(z^2/2)) * cosh (y*z)) = √(π/2) * exp (y^2/2) := by
  let f (z : ℝ) := exp (-(z^2/2)) * cosh (y*z)
  let g (t z : ℝ) := exp (-(z^2/2)) * exp (t*z)
  have he (z : ℝ) : f |z| = (g y z + g (-y) z)/2 := by
    unfold f g
    rw [sq_abs, neg_mul, show cosh (y*|z|) = cosh (y*z) by
      rcases le_total 0 z with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, cosh_neg], Real.cosh_eq]
    ring
  have hi (t : ℝ) : Integrable (g t) := by
    by_contra h
    have hu := integral_undef h
    unfold g at hu
    rw [davis_shifted_gaussian] at hu
    exact (by positivity : 0 < exp (t^2/2) * √(π/(1/2))).ne' hu
  have hh := integral_comp_abs (f := f)
  simp_rw [he] at hh
  rw [integral_div, integral_add (hi y) (hi (-y)), show (∫ z, g y z) = _ from davis_shifted_gaussian y,
    show (∫ z, g (-y) z) = _ from davis_shifted_gaussian (-y), neg_sq] at hh
  have hr : √(π/(1/2)) = 2*√(π/2) := by
    rw [show π/(1/2) = 2^2 * (π/2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [hr] at hh
  change (∫ z in Ioi (0:ℝ), f z) = _
  linarith

theorem davisGaussian_cosh_integrable (y : ℝ) :
    IntegrableOn (fun z : ℝ => exp (-(z^2/2)) * cosh (y*z)) (Ioi 0) := by
  by_contra h
  have hz : (∫ z in Ioi (0:ℝ), exp (-(z^2/2)) * cosh (y*z)) = 0 := integral_undef h
  rw [davisGaussian_cosh] at hz
  exact (by positivity : 0 < √(π/2) * exp (y^2/2)).ne' hz

private theorem davisGaussian_prod (y : ℝ) :
    Integrable (Function.uncurry (fun u z : ℝ => exp (-(z^2/2)) * cosh (u*z)))
      ((volume.restrict (uIoc 0 y)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (Continuous.aestronglyMeasurable (by
    unfold Function.uncurry; fun_prop))).mpr ?_
  constructor
  · exact Filter.Eventually.of_forall fun x => davisGaussian_cosh_integrable x
  · have he (u z : ℝ) : ‖exp (-(z^2/2)) * cosh (u*z)‖ = exp (-(z^2/2)) * cosh (u*z) :=
      (Real.norm_eq_abs _).trans (abs_of_pos (mul_pos (exp_pos _) (cosh_pos _)))
    simp only [Function.uncurry, he, davisGaussian_cosh]
    exact Continuous.integrableOn_uIoc (by fun_prop)

private theorem davisGaussian_inner (y : ℝ) {z : ℝ} (hz : 0 < z) :
    (∫ u in (0:ℝ)..y, exp (-(z^2/2)) * cosh (u*z)) =
      exp (-(z^2/2)) * sinh (y*z) / z := by
  have hd (u : ℝ) : HasDerivAt (fun t => exp (-(z^2/2)) * sinh (t*z) / z)
      (exp (-(z^2/2)) * cosh (u*z)) u := by
    convert ((((hasDerivAt_id' u).mul_const z).sinh).const_mul
      (exp (-(z^2/2)))).div_const z using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem davisGaussian_sinh (y : ℝ) :
    (∫ z in Ioi (0:ℝ), exp (-(z^2/2)) * sinh (y*z) / z) =
      √(π/2) * ∫ u in (0:ℝ)..y, exp (u^2/2) := by
  have h := intervalIntegral_integral_swap (davisGaussian_prod y)
  simp_rw [davisGaussian_cosh] at h
  rw [intervalIntegral.integral_const_mul] at h
  refine Eq.trans ?_ h.symm
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun z hz => (davisGaussian_inner y hz).symm

/-- The ratio in equation (gauss), including its sharp upper bound. -/
theorem davisGaussian_ratio (y : ℝ) :
    (∫ z in Ioi (0:ℝ), exp (-(z^2/2)) * sinh (y*z) / z) /
      (∫ z in Ioi (0:ℝ), exp (-(z^2/2)) * cosh (y*z)) = davisPhi y ∧
    davisPhi y ≤ 1 / davisAlpha := by
  refine ⟨?_, davisPhi_le_max _⟩
  rw [davisGaussian_sinh, davisGaussian_cosh, mul_div_mul_left _ _ (by positivity),
    davisPhi, Real.exp_neg, div_eq_inv_mul]

end ThresholdHC.SharpConstants
end

/-!
# Exact fair survival and its leading constant

The discrete antiderivative Q telescopes on the central interval.
Its value at the last live edge gives the total survival probability
without a passage through a Riemann sum.
-/

noncomputable section

open Real Filter Topology

namespace ThresholdHC.SharpConstants

private theorem heatMass_inward (n i j : ℕ) (hj : j ≤ n) (hi : i ≤ j)
    (hp : i%2 = j%2) (h : 0 < heatMass n j) : 0 < heatMass n i := by
  induction j using Nat.twoStepInduction with
  | zero => rwa [show i = 0 by omega]
  | one => rwa [show i = 1 by omega]
  | more j ih _ =>
    by_cases he : i = j+2
    · rwa [he]
    apply ih (by omega) (by omega) (by omega)
    have h' : 0 < heatRaw n (j+2) := by simpa [heatMass] using h
    have hg : 0 < heatRaw n j := lt_of_not_ge (fun hh =>
      (heatRaw_outward n j (by omega) hh).not_ge h'.le)
    exact lt_of_lt_of_le hg (le_max_right _ _)

private theorem heatMass_last (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ k%2=n%2 ∧ 0 < heatMass n k ∧
      ∀ j ≤ n+2, j%2=n%2 → (0 < heatMass n j ↔ j ≤ k) := by
  let S := (Finset.range (n+1)).filter (fun j => j%2=n%2 ∧ 0 < heatMass n j)
  have hn : n%2 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
    rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h <;> rw [h] <;> simp <;> positivity
  have hne : S.Nonempty := ⟨_,hn⟩
  let k := S.max' hne
  obtain ⟨hi,hp,hk⟩ := Finset.mem_filter.mp (show k ∈ S from S.max'_mem hne)
  have hb : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  refine ⟨k,hb,hp,hk,?_⟩
  intro j hj hpar
  refine ⟨?_, fun h => heatMass_inward n j k hb h (hpar.trans hp.symm) hk⟩
  intro h
  have he : j ≠ n+2 := by rintro rfl; simp at h
  exact Finset.le_max' S j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hpar, h⟩)

private theorem heatMass_telescope (n k : ℕ) (hpar : k%2=n%2) (h : ∀ j ≤ n+2, j%2=n%2 →
    (0 < heatMass n j ↔ j ≤ k)) (u v : ℕ) (hn : u+v=n) :
    heatDir (u+1) v * heatQ n (min (heatAbs (u+1) v) (k+1)) -
      heatDir u (v+1) * heatQ n (min (heatAbs u (v+1)) (k+1)) =
      2 * heatMass n (heatAbs u v) := by
  have aux (a b : ℕ) (hab : a+b=n) (hle : b ≤ a) :
      heatDir (a+1) b * heatQ n (min (heatAbs (a+1) b) (k+1)) -
        heatDir a (b+1) * heatQ n (min (heatAbs a (b+1)) (k+1)) =
        2 * heatMass n (heatAbs a b) := by
    rcases hle.eq_or_lt with he | he
    · subst b
      simp [heatDir,heatAbs,heatQ]
      ring
    let s := a-b-1
    have h0 : heatAbs a b = s+1 := by unfold heatAbs s; omega
    have h1 : heatAbs (a+1) b = s+2 := by unfold heatAbs s; omega
    have h2 : heatAbs a (b+1) = s := by unfold heatAbs s; omega
    have hd : heatDir (a+1) b = 1 := ite_eq_left (by omega)
    have hd' : heatDir a (b+1) * heatQ n (min s (k+1)) = heatQ n (min s (k+1)) := by
      by_cases hl : b+1 < a
      · simp [heatDir, hl]
      · simp [show s=0 by unfold s; omega, heatQ]
    rw [h0,h1,h2,hd,one_mul,hd']
    have hh := h (s+1) (by unfold s; omega) (by unfold s; omega)
    by_cases hk : s+1 ≤ k
    · have hp : 0 < heatRaw n (s+1) := by simpa [heatMass] using hh.mpr hk
      rw [min_eq_left (by omega : s+2 ≤ k+1), min_eq_left (by omega : s ≤ k+1),
        heatQ_out, heatQ_in n s, heatMass, max_eq_right hp.le]
      ring
    · have hz := le_antisymm (le_of_not_gt (mt hh.mp hk)) (heatMass_nonneg n (s+1))
      rw [min_eq_right (by omega : k+1 ≤ s+2), min_eq_right (by unfold s at *; omega : k+1 ≤ s),
        hz, sub_self, mul_zero]
  rcases le_total v u with huv | huv
  · exact aux u v hn huv
  have he := aux v u (by omega) huv
  rw [heatDir_symm (u+1) v, heatDir_symm u (v+1), heatAbs_symm (u+1) v,
    heatAbs_symm u (v+1), heatAbs_symm u v]
  linarith

theorem heat_fair_telescope (n : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ 0 < heatMass n k ∧ heatRaw n (k+2) ≤ 0 ∧
      heatRow n (heatLive 0 n) = heatQ n (k+1) := by
  obtain ⟨k,hk,hp,hpos,h⟩ := heatMass_last n
  have he : heatRaw n (k+2) ≤ 0 := by
    by_contra! h'
    have hh := (h (k+2) (by omega) (by omega)).mp (lt_of_lt_of_le h' (le_max_right _ _))
    omega
  refine ⟨k,hk,hpos,he,?_⟩
  let F (i : ℕ) := heatDir i (n+1-i) * heatQ n (min (heatAbs i (n+1-i)) (k+1))
  have hs : ∀ i ∈ Finset.range (n+1),
      2 * heatLive 0 n i (n-i) = F (i+1) - F i := by
    intro i hi
    have hb := Finset.mem_range.mp hi
    unfold F
    rw [heatLive_fair _ _ _ (by omega), show n+1-(i+1)=n-i by omega,
      show n+1-i=n-i+1 by omega]
    exact (heatMass_telescope n k hp h i (n-i) (by omega)).symm
  have he1 : F 0 = -heatQ n (k+1) := by simp [F,heatDir,heatAbs,min_eq_right hk]
  have he2 : F (n+1) = heatQ n (k+1) := by simp [F,heatDir,heatAbs,min_eq_right hk]
  have he3 := Finset.sum_congr rfl hs
  rw [← Finset.mul_sum, Finset.sum_range_sub F, he1, he2] at he3
  unfold heatRow
  linarith

/-- Exact limiting mass of the fair walk surviving to depth n. -/
theorem heat_fair_survival :
    Tendsto (fun n : ℕ => √n * heatRow n (heatLive 0 n)) atTop (𝓝 (1/davisAlpha)) := by
  obtain ⟨C,hc,hsc⟩ := davis_heat_scaling (D := 6) (by norm_num)
  obtain ⟨K,hk,hk'⟩ := heatMass_davis_bound
  have ha := davisAlpha_pos
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => √n) atTop atTop := Real.tendsto_sqrt_atTop.comp hn
  have hlo : Tendsto (fun n : ℕ =>
      1 / (davisAlpha * √(1 + 1/(n:ℝ)) + (K+2)/√n)) atTop (𝓝 (1/davisAlpha)) := by
    have hh := ((((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn).const_add 1).sqrt.const_mul
      davisAlpha).add ((tendsto_const_nhds (x := K+2)).div_atTop hs)
    simpa only [add_zero,sqrt_one,mul_one] using! (tendsto_const_nhds (x := (1:ℝ))).div hh (by simpa using ha.ne')
  have hhi : Tendsto (fun n : ℕ => 1/davisAlpha + C/n) atTop (𝓝 (1/davisAlpha)) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop hn).const_add (1/davisAlpha)
  have both : ∀ᶠ n : ℕ in atTop,
      1 / (davisAlpha * √(1 + 1/(n:ℝ)) + (K+2)/√n) ≤ √n * heatRow n (heatLive 0 n) ∧
      √n * heatRow n (heatLive 0 n) ≤ 1/davisAlpha + C/n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,hkb,hpos,he,hq⟩ := heat_fair_telescope n
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hrt := sqrt_pos.mpr hn0
    have hrt1 := Real.one_le_sqrt.mpr hn1
    have hrt2 : 1 ≤ √(n+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
    rw [hq]
    constructor
    · have hq' : 1 ≤ (k+2:ℝ) * heatQ n (k+1) := by
        have hle : 1 ≤ (k+2:ℝ) * heatQ (n+1) (k+2) := by
          have h := he
          rw [heatRaw, div_le_iff₀ (by positivity), zero_mul, sub_nonpos] at h
          push_cast at h
          exact h
        rw [heatQ_in n (k+1)]
        exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hb : (k:ℝ) ≤ davisAlpha * √(n+1:ℝ) + K := by
        have hh := hk' n k (by omega) hpos
        rw [div_le_iff₀ (by positivity), add_mul] at hh
        refine hh.trans (add_le_add_right ?_ _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        apply mul_le_mul_of_nonneg_left _ hk.le
        nlinarith [sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)]
      have ht : davisAlpha * √(1 + 1/(n:ℝ)) + (K+2)/√n =
          (davisAlpha * √(n+1:ℝ) + K+2)/√n := by
        rw [show 1 + 1/(n:ℝ) = (n+1:ℝ)/n by field_simp, sqrt_div (by positivity)]
        ring
      rw [ht, div_le_iff₀ (by positivity)]
      calc
        _ ≤ (k+2:ℝ) * heatQ n (k+1) := hq'
        _ ≤ (davisAlpha * √(n+1:ℝ) + K+2) * heatQ n (k+1) :=
          mul_le_mul_of_nonneg_right (by linarith) (heatQ_nonneg _ _ (by omega))
        _ = _ := by field_simp
    · have hu : ((k+1:ℕ):ℝ) / √n ≤ 6 := by
        have hh := heatMass_support n k (by omega) hpos
        rw [div_le_iff₀ hrt]
        push_cast
        have hb : (k:ℝ) ≤ 5*√n := by
          nlinarith [sq_sqrt hn0.le, Nat.cast_nonneg (α := ℝ) k]
        linarith
      have hh := (hsc n (k+1) hn (by omega) hu).1
      linarith only [(abs_le.mp hh).2, davisPhi_le_max (((k+1:ℕ):ℝ)/√n)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

end ThresholdHC.SharpConstants
end

/-!
# The Davis ratio of the heat walk

Take the fair walk stopped at the earlier of the natural exit and a fixed
cap. The stopped square-root time is asymptotic to log N / (2 α). The
absolute balance differs in expectation from α times this quantity by a
bounded amount, including the contribution from walks censored at the cap.
-/

noncomputable section

open Real Filter Topology Asymptotics

namespace ThresholdHC.SharpConstants

/-- Expected square root of the capped duration, including survivors. -/
def heatFairRoot (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, heatExitProb 0 i * √(i+1:ℝ)) + heatRow N (heatLive 0 N) * √N

/-- Expected absolute balance of the capped fair walk, including survivors. -/
def heatFairAbs (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, heatRow (i+1) (fun u v => heatStop 0 i u v * heatAbs u v)) +
    heatRow N (fun u v => heatLive 0 N u v * heatAbs u v)

theorem heatFairRoot_eq (N : ℕ) :
    heatFairRoot N = ∑ n ∈ Finset.range N, heatRow n (heatLive 0 n) * (√(n+1:ℝ)-√n) := by
  unfold heatFairRoot heatExitProb
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rw [← heatRow_stop_add_live 0 n] at ih ⊢
    linarith

private theorem davis_log_sum {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ => f n * (n+1:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, f n) / log N) atTop (𝓝 a) := by
  let g (n : ℕ) := ((n+1:ℝ))⁻¹
  let G (N : ℕ) := ∑ n ∈ Finset.range N, g n
  have he (N : ℕ) : G N = (harmonic N:ℝ) := by
    simp [G, g, harmonic]
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun N : ℕ => G N - log N) atTop (𝓝 eulerMascheroniConstant) := by
    simp_rw [he]
    exact Real.tendsto_harmonic_sub_log
  have hg : Tendsto G atTop atTop := by
    simpa using! hd.add_atTop hl
  have hr : Tendsto (fun N : ℕ => G N / log N) atTop (𝓝 1) := by
    have hu := (hd.div_atTop hl).add_const 1
    rw [zero_add] at hu
    apply hu.congr'
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    field_simp
    ring
  have ho : (fun n => f n - a*g n) =o[atTop] g := by
    apply (isLittleO_iff_tendsto (fun n h => (by unfold g; positivity : 0 < g n).ne' h
      |>.elim)).mpr
    have hu := h.sub_const a
    rw [sub_self] at hu
    apply hu.congr
    intro n
    unfold g
    field_simp
  have hu := (((ho.sum_range (fun n => by unfold g; positivity) hg).tendsto_div_nhds_zero).add_const a).mul hr
  rw [zero_add, mul_one] at hu
  apply hu.congr'
  filter_upwards [hg.eventually_gt_atTop 0, hl.eventually_gt_atTop 0] with n hn hn'
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (((∑ i ∈ Finset.range n, f i) - a*G n)/G n+a)*(G n/log n) = _
  field_simp
  ring

private theorem davis_root_step (n : ℕ) (hn : 0 < n) :
    (√(n+1:ℝ)-√n) * (n+1:ℝ) =
      √n * ((1+1/(n:ℝ)) / (√(1+1/(n:ℝ)) + 1)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : √(1+1/(n:ℝ)) = √(n+1:ℝ) / √n := by
    rw [← sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [he, show 1+1/(n:ℝ) = (n+1:ℝ)/n by field_simp]
  have h1 := sq_sqrt h.le
  have h2 := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  field_simp
  nlinarith

theorem heatFairRoot_limit :
    Tendsto (fun N : ℕ => heatFairRoot N / log N) atTop (𝓝 (1/(2*davisAlpha))) := by
  have hu : Tendsto (fun n : ℕ => 1 + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).const_add 1
  have h := heat_fair_survival.mul (hu.div (hu.sqrt.add_const 1) (by norm_num))
  rw [show (1/davisAlpha)*(1/(√1+1)) = 1/(2*davisAlpha) by rw [sqrt_one]; ring] at h
  simp_rw [heatFairRoot_eq]
  apply davis_log_sum
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [mul_assoc (heatRow _ _), davis_root_step n hn]
  ring

theorem heat_fair_total (N : ℕ) :
    (∑ i ∈ Finset.range N, heatExitProb 0 i) + heatRow N (heatLive 0 N) = 1 := by
  induction N with
  | zero => simp [heatRow, heatLive]
  | succ N ih =>
    rw [Finset.sum_range_succ, heatExitProb, add_assoc, heatRow_stop_add_live]
    exact ih

theorem heatFairAbs_error :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, |heatFairAbs N - davisAlpha * heatFairRoot N| ≤ B := by
  obtain ⟨K,hk,hex⟩ := heatExit_davis_bound
  have ha := davisAlpha_pos
  have h0 : |(0:ℝ)| ≤ 1 := by norm_num
  have hx (n : ℕ) :
      |heatRow (n+1) (fun u v => heatStop 0 n u v * heatAbs u v) -
        davisAlpha * (heatExitProb 0 n * √(n+1:ℝ))| ≤ heatExitProb 0 n * (1+K) := by
    rw [heatExitProb, mul_left_comm, ← heatRow_mul, ← heatRow_sub, ← heatRow_mul]
    apply heatRow_abs_le
    intro u v hn
    rw [← mul_sub, abs_mul, abs_of_nonneg (heatStop_nonneg h0 _ _ _ hn)]
    rcases (heatStop_nonneg h0 n u v hn).eq_or_lt with he | hp
    · simp [← he]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (hex n _ (by unfold heatAbs; omega) (heatStop_davis_exit h0 hn hp)).trans
      (add_le_add_right (div_le_self hk.le (Real.one_le_sqrt.mpr (by simp))) _)
  have hl (N : ℕ) :
      |heatRow N (fun u v => heatLive 0 N u v * heatAbs u v) -
        davisAlpha * (heatRow N (heatLive 0 N) * √N)| ≤ 4 * exp 55 * (3+davisAlpha) := by
    have hu : heatRow N (heatLive 0 N) ≤ 4 * exp 55 / √(N+1:ℝ) := by
      simpa using heat_tail h0 N
    rw [mul_left_comm, ← heatRow_mul, ← heatRow_sub]
    refine le_trans (b := heatRow N (heatLive 0 N) * ((3+davisAlpha)*√(N+1:ℝ))) ?_ ?_
    · rw [← heatRow_mul]
      apply heatRow_abs_le
      intro u v hn
      rw [← mul_sub, abs_mul, abs_of_nonneg (heatLive_nonneg h0 _ _ _ hn)]
      by_cases he : heatLive 0 N u v = 0
      · simp [he]
      apply mul_le_mul_of_nonneg_left _ (heatLive_nonneg h0 _ _ _ hn)
      rw [abs_le]
      have hv := heatLive_support hn he
      have hw := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (show (N:ℝ) ≤ N+1 by linarith)) ha.le
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (heatAbs u v),
        sqrt_nonneg (N:ℝ), sqrt_nonneg (N+1:ℝ)]
    · refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
      field_simp
  refine ⟨1 + K + 4*exp 55*(3+davisAlpha), by positivity, ?_⟩
  intro N
  unfold heatFairAbs heatFairRoot
  rw [mul_add, add_sub_add_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (hl N)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i (_ : i ∈ Finset.range N) => hx i)).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (by positivity)
    (by linarith [heat_fair_total N, heatSurvival_nonneg h0 N])

/-- The fair walk with deterministic cap N approaches the Davis ratio. -/
theorem heat_davis_ratio :
    Tendsto (fun N => heatFairAbs N / heatFairRoot N) atTop (𝓝 davisAlpha) := by
  obtain ⟨B,hb,h⟩ := heatFairAbs_error
  have ha := davisAlpha_pos
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto heatFairRoot atTop atTop := by
    apply (heatFairRoot_limit.pos_mul_atTop (by positivity) hl).congr'
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (ne_of_gt hn)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_const_nhds (x := B)).div_atTop ht)
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  change ‖heatFairAbs n / heatFairRoot n - davisAlpha‖ ≤ _
  rw [Real.norm_eq_abs, div_sub' hn.ne', abs_div, abs_of_pos hn, mul_comm (heatFairRoot n) davisAlpha]
  exact div_le_div_of_nonneg_right (h n) hn.le

end ThresholdHC.SharpConstants
end
