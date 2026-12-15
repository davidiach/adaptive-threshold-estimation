import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a renewal age estimate to the quintic variance allowance

The duration t and the shifted age g are measured in units of the cap.
Each outcome of the first call may have its own conditional age law.
-/

noncomputable section
namespace ThresholdHC.Quintic
open Finset

private theorem age_majorant {k t g : ℝ} (hk : 25-25/164 ≤ k)
    (ht : t ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    k/(k-t-g) ≤ k/(k-t)*(1+g/(k-2)) := by
  have hp : 0 < k := by linarith
  have h₁ : 0 < k-t-g := by linarith
  have h₂ : 0 < k-t := by linarith
  have h₃ : 0 < k-2 := by linarith
  field_simp
  linarith only [mul_nonneg hg (show 0 ≤ 2-t-g by linarith)]

private theorem age_secant {k t : ℝ} (hk : 25-25/164 ≤ k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    k/(k-t)*(1+(0.363+0.685^11+1/82)/(k-2)) ≤ 1.0172+0.04266*t := by
  have hp : 0 < k := by linarith
  have h₁ : 0 < k-1 := by linarith
  have h₂ : 0 < k-2 := by linarith
  have h₃ : 0 < k-t := by linarith
  have hδ : 1+(0.363+0.685^11+1/82)/(k-2) ≤ 1.0172 := by
    rw [← le_sub_iff_add_le', div_le_iff₀ h₂]
    linarith
  have hsec : k/(k-t) ≤ 1+t/(k-1) := by
    field_simp
    linarith only [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hr : 1.0172/(k-1) ≤ 0.04266 := by
    rw [div_le_iff₀ h₁]
    linarith
  calc
    _ ≤ k/(k-t)*1.0172 := mul_le_mul_of_nonneg_left hδ (by positivity)
    _ ≤ (1+t/(k-1))*1.0172 := mul_le_mul_of_nonneg_right hsec (by norm_num)
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at hr ⊢
      linarith only [mul_le_mul_of_nonneg_left hr ht]

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Integrating the shifted age over a conditional law yields an affine
upper bound in the normalized cost t of the first call. -/
theorem conditional_age {k t : ℝ} (hk : 25-25/164 ≤ k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (q g : J → ℝ)
    (hq : ∀ j, 0 ≤ q j) (hq' : ∑ j, q j = 1)
    (hg : ∀ j, 0 ≤ g j) (hg' : ∀ j, g j ≤ 1)
    (hmean : ∑ j, q j*g j ≤ 0.363+0.685^11+1/82) :
    ∑ j, q j*(k/(k-t-g j)) ≤ 1.0172+0.04266*t := by
  have h₂ : 0 < k-2 := by linarith
  have h₃ : 0 < k-t := by linarith
  have hp : 0 < k := by linarith
  calc
    _ ≤ ∑ j, q j*(k/(k-t)*(1+g j/(k-2))) := by
      apply sum_le_sum
      exact fun j _ => mul_le_mul_of_nonneg_left (age_majorant hk ht' (hg j) (hg' j)) (hq j)
    _ = k/(k-t)*((∑ j, q j)+(∑ j, q j*g j)/(k-2)) := by
      simp only [div_eq_mul_inv]
      rw [sum_mul, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ k/(k-t)*(1+(0.363+0.685^11+1/82)/(k-2)) := by
      rw [hq']
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (div_le_div_of_nonneg_right hmean h₂.le) _) (by positivity)
    _ ≤ _ := age_secant hk ht ht'

private theorem centered_quadratic (z u : ℝ) :
    0.04266*(z-u)^2 ≤ 0.043*z^2+6*u^2 := by
  linarith only [sq_nonneg (17*z+2133*u), sq_nonneg u]

/-- The extra square from the duration correction is paid for by
subtracting the squared mean in the constant term. -/
theorem remove_center (p z t : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (ht : ∀ i, 0 ≤ t i) (hc : ∑ i, p i*t i ≤ 0.16) :
    ∑ i, p i*(z i-∑ j, p j*z j)^2*(1.0172+0.04266*t i) ≤
      ∑ i, p i*(z i^2*(1.0172+0.043*t i)) := by
  let u := ∑ i, p i*z i
  let E := ∑ i, p i*(z i^2*(1.0172+0.043*t i))
  calc
    _ ≤ E+((1.0172*u^2)*(∑ i, p i)-2*1.0172*u*(∑ i, p i*z i)
         +6*u^2*(∑ i, p i*t i)) := by
      unfold E
      rw [mul_sum _ _ (1.0172*u^2), mul_sum _ _ (2*1.0172*u), mul_sum _ _ (6*u^2),
        ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      change p i*(z i-u)^2*_ ≤ _
      linarith only [mul_le_mul_of_nonneg_left (centered_quadratic (z i) u)
        (mul_nonneg (hp i) (ht i))]
    _ ≤ E := by
      rw [hp']
      change E+((1.0172*u^2)*1-2*1.0172*u*u+6*u^2*(∑ i, p i*t i)) ≤ E
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg u), sq_nonneg u]

/-- Variance allowance for a finite joint duration and payment law.
The scale is expected cost divided by P. The last hypothesis is the
reciprocal-count inequality written in units of the cap. -/
theorem variance_bound {k scale variance : ℝ} (hk : 25-25/164 ≤ k)
    (hs : 0 ≤ scale) (p z t : ι → ℝ) (q g : ι → J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1) (hc : ∑ i, p i*t i ≤ 0.16)
    (hq : ∀ i j, 0 ≤ q i j) (hq' : ∀ i, ∑ j, q i j = 1)
    (hg : ∀ i j, 0 ≤ g i j) (hg' : ∀ i j, g i j ≤ 1)
    (hmean : ∀ i, ∑ j, q i j*g i j ≤ 0.363+0.685^11+1/82)
    (hrec : variance ≤ scale*(∑ i, p i*(z i-∑ j, p j*z j)^2*
      (∑ j, q i j*(k/(k-t i-g i j))))) :
    variance ≤ scale*(∑ i, p i*(z i^2*(1.0172+0.043*t i))) := by
  apply hrec.trans
  apply mul_le_mul_of_nonneg_left _ hs
  apply le_trans _ (remove_center p z t hp hp' ht hc)
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (conditional_age hk (ht i) (ht' i) (q i) (g i) (hq i) (hq' i) (hg i) (hg' i) (hmean i))
    (mul_nonneg (hp i) (sq_nonneg _))

end ThresholdHC.Quintic
