import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection bound for mixtures of gaps

The input per gap consists of an absolute bias bound f, two scaled moment
terms a and b, and a desired risk bound w. The conclusion retains the
subtraction of the square of the difference of the aggregate terms.
-/

noncomputable section
namespace ThresholdHC.Quintic
open Finset

/-- Completing the square controls the projected bias for any nonnegative
upper bound on the bias. -/
theorem projection {k η f y p : ℝ} (hk : 0 < k) (hd : 0 < 1 - k * η^2)
    (hf : 0 ≤ f) (hp : f - η*y ≤ p) :
    f^2 - y^2/k ≤ p^2/(1-k*η^2) := by
  calc
    _ ≤ (p+η*y)^2 - y^2/k := by
      have h : f ≤ p + η*y := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hf (hf.trans h))]
    _ ≤ _ := by
      rw [le_div_iff₀ hd]
      field_simp
      linarith only [sq_nonneg (k*η*p - (1-k*η^2)*y)]

private theorem cross_bound {x y u v s t d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : x^2/d + y^2/k ≤ s^2)
    (hb : u^2/d + v^2/k ≤ t^2) :
    x*u/d + y*v/k ≤ s*t := by
  have hc : (x*u/d + y*v/k)^2 ≤ (s*t)^2 := by
    calc
      _ ≤ (x^2/d + y^2/k) * (u^2/d + v^2/k) := by
        field_simp
        linarith only [mul_nonneg (mul_nonneg hd.le hk.le) (sq_nonneg (x*v-y*u))]
      _ ≤ s^2*t^2 := mul_le_mul ha hb (by positivity) (sq_nonneg _)
      _ = _ := by ring
  nlinarith only [hc, mul_nonneg hs ht]

variable {ι : Type*} [Fintype ι]

private theorem weighted_norm {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (m x y w : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, x i ^ 2/d + y i ^ 2/k ≤ w i ^ 2) :
    (∑ i, m i*x i)^2/d + (∑ i, m i*y i)^2/k ≤ (∑ i, m i*w i)^2 := by
  have hp : ∀ i j, m i*x i*(m j*x j)/d + m i*y i*(m j*y j)/k ≤
                     m i*w i*(m j*w j) := by
    intro i j
    have hc := mul_le_mul_of_nonneg_left (cross_bound hd hk (hw i) (hw j) (h i) (h j))
        (mul_nonneg (hm i) (hm j))
    convert hc using 1 <;> ring
  simp only [pow_two, div_eq_mul_inv, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  simpa only [div_eq_mul_inv] using hp i j

/-- If every gap satisfies the projected test, the squared bias and
variance bound for the whole mixture is bounded by the squared total target.
The weights can be arbitrary nonnegative masses. -/
theorem finite_mixture {k η : ℝ} (hk : 0 < k) (hd : 0 < 1-k*η^2)
    (m f a b w : ι → ℝ) (hm : ∀ i, 0 ≤ m i) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, 0 ≤ w i)
    (test : ∀ i, (max 0 (f i-η*(a i-b i)))^2/(1-k*η^2)
                 + (a i+b i)^2/k ≤ w i^2) :
    (∑ i, m i*f i)^2 + 4*(∑ i, m i*a i)*(∑ i, m i*b i)/k
      ≤ (∑ i, m i*w i)^2 := by
  let p := fun i => max 0 (f i-η*(a i-b i))
  have hnorm := weighted_norm hd hk m p (fun i => a i+b i) w hm hw test
  have hgate : (∑ i, m i*f i) - η*((∑ i, m i*a i) - ∑ i, m i*b i) ≤
      ∑ i, m i*p i := by
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (le_max_right 0 (f i-η*(a i-b i))) (hm i)
      using 1
    ring
  have hproj := projection hk hd (sum_nonneg (fun i _ => mul_nonneg (hm i) (hf i))) hgate
  simp only [mul_add, sum_add_distrib] at hnorm
  calc
    _ = ((∑ i, m i*f i)^2 - ((∑ i, m i*a i) - ∑ i, m i*b i)^2/k)
          + ((∑ i, m i*a i) + ∑ i, m i*b i)^2/k := by ring
    _ ≤ _ := (add_le_add_left hproj _).trans hnorm


open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

private theorem integral_norm {μ : Measure Ω} {d k : ℝ} (hd : 0 < d) (hk : 0 < k)
    (x y w : Ω → ℝ) (ix : Integrable x μ) (iy : Integrable y μ) (iw : Integrable w μ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ^ 2/d + y i ^ 2/k ≤ w i ^ 2) :
    (∫ i, x i ∂μ)^2/d + (∫ i, y i ∂μ)^2/k ≤ (∫ i, w i ∂μ)^2 := by
  have hp (j : Ω) : (∫ i, x i ∂μ)*x j/d + (∫ i, y i ∂μ)*y j/k ≤ (∫ i, w i ∂μ)*w j := by
    have H := integral_mono (((ix.mul_const (x j)).div_const d).add
      ((iy.mul_const (y j)).div_const k)) (iw.mul_const (w j))
      (fun i => cross_bound hd hk (hw i) (hw j) (h i) (h j))
    simp only [Pi.add_apply] at H
    rw [integral_add ((ix.mul_const (x j)).div_const d)
      ((iy.mul_const (y j)).div_const k)] at H
    simpa only [integral_div, integral_mul_const] using H
  have H := integral_mono (((ix.const_mul (∫ i, x i ∂μ)).div_const d).add
    ((iy.const_mul (∫ i, y i ∂μ)).div_const k)) (iw.const_mul (∫ i, w i ∂μ)) hp
  simp only [Pi.add_apply] at H
  rw [integral_add ((ix.const_mul (∫ i, x i ∂μ)).div_const d)
    ((iy.const_mul (∫ i, y i ∂μ)).div_const k)] at H
  simpa only [integral_div, integral_const_mul, pow_two] using H

/-- The gap law may be any measure for which the inputs are integrable.
Here f is signed. Its absolute value bounds the conditional bias for either sign. -/
theorem integral_mixture {μ : Measure Ω} {k η : ℝ} (hk : 0 < k) (hd : 0 < 1-k*η^2)
    (f a b w : Ω → ℝ) (ifn : Integrable f μ) (ia : Integrable a μ)
    (ib : Integrable b μ) (iw : Integrable w μ) (hw : ∀ i, 0 ≤ w i)
    (test : ∀ i, (max 0 (|f i|-η*(a i-b i)))^2/(1-k*η^2)
                 + (a i+b i)^2/k ≤ w i^2) :
    (∫ i, |f i| ∂μ)^2 + 4*(∫ i, a i ∂μ)*(∫ i, b i ∂μ)/k
      ≤ (∫ i, w i ∂μ)^2 := by
  let p := fun i => max 0 (|f i|-η*(a i-b i))
  have ip : Integrable p μ := (integrable_zero Ω ℝ μ).sup
      (ifn.abs.sub ((ia.sub ib).const_mul η))
  have hnorm := integral_norm hd hk p (fun i => a i+b i) w ip (ia.add ib) iw hw test
  have hgate : (∫ i, |f i| ∂μ) - η*((∫ i, a i ∂μ) - ∫ i, b i ∂μ) ≤
      ∫ i, p i ∂μ := by
    have H := integral_mono (ifn.abs.sub ((ia.sub ib).const_mul η)) ip
      (fun i => le_max_right 0 (|f i|-η*(a i-b i)))
    simp only [Pi.sub_apply] at H
    have it : Integrable (fun i => η*(a i-b i)) μ := (ia.sub ib).const_mul η
    rw [integral_sub ifn.abs it, integral_const_mul, integral_sub ia ib] at H
    exact H
  have hproj := projection hk hd (integral_nonneg (fun i => abs_nonneg (f i))) hgate
  rw [integral_add ia ib] at hnorm
  calc
    _ = ((∫ i, |f i| ∂μ)^2 - ((∫ i, a i ∂μ) - ∫ i, b i ∂μ)^2/k)
          + ((∫ i, a i ∂μ) + ∫ i, b i ∂μ)^2/k := by ring
    _ ≤ _ := (add_le_add_left hproj _).trans hnorm

end ThresholdHC.Quintic
