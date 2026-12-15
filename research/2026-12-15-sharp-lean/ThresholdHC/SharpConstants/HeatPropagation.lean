import ThresholdHC.SharpConstants.HeatBox
import ThresholdHC.SharpConstants.HeatBarriers

/-!
# Propagation through the heat walk

Here u is one minus the parent-to-child square-root ratio. The two
identities clear the odd and even parts of each one-step difference.
Truncating the negative outer weight requires different arguments for
the upper and lower barrier.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.HeatStrip
open Real

set_option maxHeartbeats 1500000 in
theorem upper_identity (y u t : ℝ) (hr : 0 < 1-u) (he : t^2 = u*(2-u)) :
    (1-u)^5 * (upper y - (1-u)*upper ((y-t)/(1-u))) * 1000000 =
      u*upperD y u - t*upperJ y u := by
  have aux (r : ℝ) (h : 0 < r) :
      r^5 * (upper y - r*upper ((y-t)/r)) * 1000000 =
        r^5 * (upper y * 1000000) - (802000*r^6 - 439695*(y-t)*r^5 + 393436*(y-t)^2*r^4 - 274461*(y-t)^3*r^3 + 173857*(y-t)^4*r^2 -
          73177*(y-t)^5*r + 15043*(y-t)^6) := by
    unfold upper
    field_simp
  rw [aux (1-u) hr]
  unfold upper upperD upperJ
  linear_combination (-15043*t^4 + t^3*(73177*u + 90258*y - 73177) + t^2*(-158814*u^2 - 365885*u*y + 317628*u -
          225645*y^2 + 365885*y - 173857) + t*(201284*u^3 + 605170*u^2*y - 603852*u^2 +
          731770*u*y^2 - 1210340*u*y + 677029*u + 300860*y^3 - 731770*y^2 + 695428*y - 274461) -
          234622*u^4 - 457498*u^3*y + 938488*u^3 - 817497*u^2*y^2 + 1372494*u^2*y - 1551503*u^2 -
          731770*u*y^3 + 1634994*u*y^2 - 1738379*u*y + 1226030*u - 225645*y^4 + 731770*y^3 -
          1043142*y^2 + 823383*y - 393436) * he

set_option maxHeartbeats 1500000 in
theorem lower_identity (y u t : ℝ) (hr : 0 < 1-u) (he : t^2 = u*(2-u)) :
    (1-u)^5 * (lower y - (1-u)*lower ((y-t)/(1-u))) * 1000000 =
      u*lowerD y u - t*lowerJ y u := by
  have aux (r : ℝ) (h : 0 < r) :
      r^5 * (lower y - r*lower ((y-t)/r)) * 1000000 =
        r^5 * (lower y * 1000000) - (794000*r^6 - 449653*(y-t)*r^5 + 401000*(y-t)^2*r^4 - 274845*(y-t)^3*r^3 + 155975*(y-t)^4*r^2 -
          52355*(y-t)^5*r + 7446*(y-t)^6) := by
    unfold lower
    field_simp
  rw [aux (1-u) hr]
  unfold lower lowerD lowerJ
  linear_combination (-7446*t^4 + t^3*(52355*u + 44676*y - 52355) + t^2*(-148529*u^2 - 261775*u*y + 297058*u - 111690*y^2
          + 261775*y - 155975) + t*(222490*u^3 + 579224*u^2*y - 667470*u^2 + 523550*u*y^2 -
          1158448*u*y + 719825*u + 148920*y^3 - 523550*y^2 + 623900*y - 274845) - 252471*u^4 -
          562760*u^3*y + 1009884*u^3 - 824160*u^2*y^2 + 1688280*u^2*y - 1655909*u^2 - 523550*u*y^3
          + 1648320*u*y^2 - 1950055*u*y + 1292050*u - 111690*y^4 + 523550*y^3 - 935850*y^2 +
          824535*y - 401000) * he

private theorem endpoints {y u p D J lo hi : ℝ} (hl : lo ≤ p) (hu : p ≤ hi) :
    min (comparePolynomial y u lo D J) (comparePolynomial y u hi D J) ≤
      comparePolynomial y u p D J ∧ comparePolynomial y u p D J ≤
      max (comparePolynomial y u lo D J) (comparePolynomial y u hi D J) := by
  let k := -(1-u)^2*y^2*D-y*(1-y^2)*(2-u)*J
  rcases le_total 0 k with h|h
  · have a := mul_nonneg (sub_nonneg.mpr hl) h
    have b := mul_nonneg (sub_nonneg.mpr hu) h
    refine ⟨le_trans (min_le_left _ _) ?_,le_trans ?_ (le_max_right _ _)⟩
    all_goals unfold k at a b; unfold comparePolynomial; linarith only [a,b]
  · have a := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h
    have b := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h
    refine ⟨le_trans (min_le_right _ _) ?_,le_trans ?_ (le_max_left _ _)⟩
    all_goals unfold k at a b; unfold comparePolynomial; linarith only [a,b]

private theorem upper_truncation (a b d j : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : 0 ≤ a*(d-j) + b*(d+j)) :
    0 ≤ max 0 a*(d-j) + max 0 b*(d+j) := by
  rw [max_eq_right ha]
  rcases le_total 0 b with hb|hb
  · rwa [max_eq_right hb]
  rw [max_eq_left hb, zero_mul, add_zero]
  rcases le_total 0 (d-j) with hj|hj
  · exact mul_nonneg ha hj
  linarith only [h, mul_nonpos_of_nonpos_of_nonneg hb (show 0 ≤ d+j by linarith)]

private theorem lower_truncation (a b d j : ℝ) (ha : 0 ≤ a) (hd : d ≤ j)
    (h : a*(d-j) + b*(d+j) ≤ 0) :
    max 0 a*(d-j) + max 0 b*(d+j) ≤ 0 := by
  rw [max_eq_right ha]
  rcases le_total 0 b with hb|hb
  · rwa [max_eq_right hb]
  rw [max_eq_left hb, zero_mul, add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hd)

private theorem test_identity (F : ℝ → ℝ) (y t u p D J : ℝ)
    (h : ∀ z : ℝ, z^2=u*(2-u) →
      (1-u)^5*(F y-(1-u)*F ((y-z)/(1-u)))*1000000=u*D-z*J)
    (ht : t^2=u*(2-u)) :
    (1-u)^5*1000000 * test F y t (1-u) p =
      max 0 (shift y t (1-u) p) * (u*D-t*J) +
      max 0 (shift y (-t) (1-u) p) * (u*D+t*J) := by
  have hh := h (-t) (by rwa [neg_sq])
  rw [sub_neg_eq_add,neg_mul,sub_neg_eq_add] at hh
  rw [test,←h t ht,←hh]
  ring

private theorem compare_identity (y t u p D J : ℝ) (ht : t^2=u*(2-u)) :
    shift y t (1-u) p * (u*D-t*J) + shift y (-t) (1-u) p * (u*D+t*J) =
      2*u*comparePolynomial y u p D J := by
  unfold shift comparePolynomial
  linear_combination (-2*y*(1+(1-y^2)*p)*J)*ht

theorem rectangle_verified : rectangle := by
  intro y t r p hy hy' ht ht' hr he hp hp' hlo hhi
  let u := 1-r
  have hru : 1-u = r := by unfold u; ring
  have hu : 0 ≤ u := sub_nonneg.mpr (by nlinarith)
  have he' : t^2=u*(2-u) := by unfold u; linarith
  have hh : 0 < 1-u := by rw [hru]; exact hr
  have hu' : u ≤ 1/2047 := by
    have hm : 1023/1024 ≤ r := by nlinarith [pow_le_pow_left₀ ht.le ht' 2]
    have hn : 2047/1024 ≤ 2-u := by unfold u; linarith
    linarith only [he',mul_le_mul_of_nonneg_left hn hu,pow_le_pow_left₀ ht.le ht' 2]
  have hl : minP u y ≤ p := by simpa only [minP,←he',low] using hlo
  have hh' : p ≤ maxP u y := by simpa only [maxP,←he',high] using hhi
  have hp₀ : 0 ≤ shift y t (1-u) p := by
    have h₁ : 0 ≤ 1-y^2*p := by linarith
    have h₂ : 0 ≤ 1+(1-y^2)*p := by linarith
    unfold shift
    positivity
  have hw : 0 < (1-u)^5*1000000 := by positivity
  rw [←hru]
  constructor
  · have hcmp : comparePolynomial y u p (lowerD y u) (lowerJ y u) ≤ 0 := by
      exact le_trans (endpoints (y:=y) (u:=u) (D:=lowerD y u) (J:=lowerJ y u) hl hh').2 (max_le
        (by linarith only [lower_minP y u hy hy' hu hu'])
        (by linarith only [lower_maxP y u hy hy' hu hu']))
    have hd : u*lowerD y u ≤ t*lowerJ y u := by
      calc
        _ ≤ u*(32*(2-u)*lowerJ y u) := mul_le_mul_of_nonneg_left
          (by linarith only [lowerD_le y u hy hy' hu hu']) hu
        _ = 32*t^2*lowerJ y u := by rw [he']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left ht' ht.le])
          (lowerJ_nonneg y u hy hy' hu hu')
    apply nonpos_of_mul_nonpos_right _ hw
    rw [test_identity lower y t u p (lowerD y u) (lowerJ y u)
      (fun z hz => lower_identity y u z hh hz) he']
    apply lower_truncation _ _ _ _ hp₀ hd
    rw [compare_identity _ _ _ _ _ _ he']
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcmp
  · have hcmp : 0 ≤ comparePolynomial y u p (upperD y u) (upperJ y u) := by
      exact le_trans (le_min
        (by linarith only [upper_minP y u hy hy' hu hu'])
        (by linarith only [upper_maxP y u hy hy' hu hu'])) (endpoints (y:=y) (u:=u) (D:=upperD y u) (J:=upperJ y u) hl hh').1
    apply nonneg_of_mul_nonneg_right _ hw
    rw [test_identity upper y t u p (upperD y u) (upperJ y u)
      (fun z hz => upper_identity y u z hh hz) he']
    apply upper_truncation _ _ _ _ hp₀ (mul_nonneg hu (upperD_nonneg y u hy hy' hu hu'))
    rw [compare_identity _ _ _ _ _ _ he']
    exact mul_nonneg (by positivity) hcmp

theorem finite_checks_suffice (hb : base)
    (hx : ∀ n : ℕ, 400 ≤ n → n < 1023 → heatSharpExit n)
    (he : ∀ x : ℝ, 0 < x → x ≤ 1 → ∑ n ∈ Finset.range 400, heatSharpResidual x n ≤ 0)
    (μ : MeasureTheory.Measure ThresholdHC.Tier6.Gap) [MeasureTheory.IsProbabilityMeasure μ]
    (hi : MeasureTheory.Integrable (fun d : ThresholdHC.Tier6.Gap => d.val⁻¹) μ) :
    (∫ d : ThresholdHC.Tier6.Gap, heatWork (2*d.val) ∂μ) *
      (∫ d : ThresholdHC.Tier6.Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : ThresholdHC.Tier6.Gap, d.val⁻¹ ∂μ)^2 / 8 :=
  product rectangle_verified hb hx he μ hi

end ThresholdHC.SharpConstants.HeatStrip
end
