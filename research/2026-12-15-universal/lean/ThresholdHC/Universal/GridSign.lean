import ThresholdHC.Universal.GridPositive
import ThresholdHC.Universal.GridScaleProof

/-!
# Soundness of the packed sign comparisons

Both inequalities are homogeneous of degree two in the scaled cost
denominator, bias and width, so their common integer scale cancels.
-/

namespace ThresholdHC.Universal.Series.Grid
open PackedGrid

theorem rep_signedC (x y : ℝ) (v : ℤ) :
    Rep bits stride x y (signedC v) (v:ℝ) := by
  have h := (rep_lit bits stride x y v.toNat).sub (rep_lit bits stride x y (-v).toNat)
  have he : (v.toNat:ℝ) - ((-v).toNat:ℝ) = v := by
    exact_mod_cast (show (v.toNat:ℤ) - ((-v).toNat:ℤ) = v by omega)
  rw [he] at h
  exact h

theorem rep_sc (x y : ℝ) (hi low : Bool) {j i : ℕ} (hj : j ≤ 35) (hi' : i ≤ 6) :
    Rep bits stride x y (signedC (scale hi low j i))
      ((C:ℝ)*coeff (kval hi) (Hval low) j i) := by
  rw [← scale_eq hi low hj hi']
  exact rep_signedC x y _

theorem rep_packed {x y X B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hi _low _last : Bool)
    {U W S F V : Code} {s f v : ℝ}
    (hU : Rep bits stride x y U X) (hW : Rep bits stride x y W B)
    (hS : Rep bits stride x y S (C*s)) (hF : Rep bits stride x y F (C*f))
    (hV : Rep bits stride x y V (C*v)) (ht : both (pnum hi) U W S F V = true) :
    let p : ℝ := pnum hi
    0 ≤ (4*1011^2*p)*s^2 - 2000^2 * (p*f^2+36*v^2) ∧
    0 ≤ (4*1011^2*p*(288-p))*s^2*B^2 - 2000^2*9*2304*(p*f^2+36*v^2)*X^2 := by
  have cp : 0 < (C:ℝ)^2 := by unfold C; positivity
  have hn : pnum hi ≤ 288 := by cases hi <;> decide
  have q := rep_lit bits stride x y
  have r := ((q (pnum hi)).mul (hF.mul hF)).add ((q 36).mul (hV.mul hV))
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ht
  have ha := (((q (4*1011^2*(pnum hi))).mul (hS.mul hS)).sub
    ((q (2000^2)).mul r)).nonneg hl hx hy
  have hb := ((((q (4*1011^2*(pnum hi)*(288-pnum hi))).mul (hS.mul hS)).mul (hW.mul hW)).sub
    (((q (2000^2*9*2304)).mul r).mul (hU.mul hU))).nonneg hr hx hy
  rw [Nat.cast_mul, Nat.cast_sub hn] at hb
  push_cast at ha hb
  constructor
  · apply nonneg_of_mul_nonneg_right _ cp
    linarith only [ha]
  · apply nonneg_of_mul_nonneg_right _ cp
    linarith only [hb]

end ThresholdHC.Universal.Series.Grid
