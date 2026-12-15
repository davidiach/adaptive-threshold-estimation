import ThresholdHC.Universal.GridBase
import ThresholdHC.Universal.GridDefs

/-!
# Lifting the packed terms to the truncated series

The common denominator in GridBase simultaneously clears the finite
products in all the terms of both coordinates. These identities hold at
both endpoints of each interval, including t = 0.
-/

noncomputable section
namespace ThresholdHC.Universal.Series.Grid
open Finset

private theorem D_pos {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (i : ℕ) (hi : i < 36) :
    0 < D t i := by
  have hh : (i:ℝ) ≤ 35 := by exact_mod_cast (show i ≤ 35 by omega)
  unfold D
  nlinarith only [ht.2, mul_le_mul_of_nonneg_right hh ht.1]

private theorem biasTerm_eq {t u P y X B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (he : P*t=2*y) (hx : B*u=3*X) (k : ℝ) (low : Bool) {j : ℕ} (hj : j < 36) :
    biasTerm P y X B k low j =
      den P y B * (-u*(Hval low * (if low then 1-t/6 else 1)) *
        (Cterm t (u^2) j + correction k * Fterm t (u^2) j / 2)) := by
  calc
    _ = -u*(pref P y X B low j * B * P^3 * (Hval low*(-9)^j / (j.factorial:ℝ))) *
        (D t j * I t (2*j) * (2/(2*j+1:ℝ)) + I t (2*j) * correction k/2) := by
      unfold biasTerm
      simp only [coeff]
      rw [ip_eq he, dp_eq he]
      generalize pref P y X B low j = b
      rw [show X = B*u/3 by linarith only [hx]]
      ring_nf!
    _ = _ := by
      rw [basis ht he hx low (Hval low) hj]
      unfold Cterm Fterm
      have hd := D_pos ht j hj
      field_simp

theorem bias_eq {t u P y X B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (_hp : 0 < P) (_hb : 0 < B) (he : P*t=2*y) (hx : B*u=3*X)
    (k : ℝ) (low : Bool) {n : ℕ} (hn : n ≤ 36) :
    den P y B + (∑ j ∈ range n, biasTerm P y X B k low j) =
      den P y B * truncatedBias t u k (Hval low * (if low then 1-t/6 else 1)) n := by
  let h := Hval low * (if low then 1-t/6 else 1)
  have heq : ∑ j ∈ range n, biasTerm P y X B k low j =
      ∑ j ∈ range n, den P y B * (-u*h * (Cterm t (u^2) j + correction k * Fterm t (u^2) j / 2)) :=
    sum_congr rfl fun j hj => biasTerm_eq ht he hx k low ((mem_range.mp hj).trans_le hn)
  rw [heq, ← mul_sum, ← mul_sum, sum_add_distrib]
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  unfold truncatedBias signed h
  ring_nf

private def mid (t u : ℝ) (j : ℕ) :=
  (0.27/2+3*1.025/(32*0.27)+4*0.078*t/(32*0.27)) * Cterm t (u^2) j +
  9*0.078/(32*0.27) * Jterm t (u^2) j

private def tail (t u k : ℝ) (j : ℕ) :=
  -(4*(1.025+0.078)/(32*0.27)) * Gterm t (u^2) j -
  0.078/(32*0.27)*Fterm t (u^2) j +
  (1.025+0.078)/(32*0.27)*(correction k*(2+correction k))*Hterm t (u^2) j

private def mCoeff (t : ℝ) (j : ℕ) :=
  let L := 0.27/2+3*1.025/(32*0.27)
  let T := 4*0.078/(32*0.27)
  let U := 9*0.078/(32*0.27)
  D t j * I t (2*j) * (2/(2*j+1:ℝ)) *
    (L + U*(2*j+1)/(2*j+3) + t*(T+U*(2*j-1)/(2*j+3)))

private def tCoeff (t k : ℝ) (j : ℕ) :=
  let V := 4*(1.025+0.078)/(32*0.27)
  let F := 0.078/(32*0.27)
  let W := (1.025+0.078)/(32*0.27)
  (-V) * D t j - F * I t (2*j) + W*correction k*(2+correction k)*((1-2*(j:ℝ))/2)

private theorem mid_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (u : ℝ)
    {j : ℕ} (hj : j < 36) :
    A t (u^2) j / D t j * mCoeff t j = mid t u j := by
  have hd := D_pos ht j hj
  unfold mCoeff mid Jterm Cterm
  field_simp
  ring_nf

private theorem tail_eq {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (u k : ℝ)
    {j : ℕ} (hj : j < 36) :
    A t (u^2) j / D t j * tCoeff t k j = tail t u k j := by
  have hd := D_pos ht j hj
  unfold tCoeff tail Gterm Fterm Hterm
  field_simp

private theorem widthTerm_eq {t u P y X B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (he : P*t=2*y) (hx : B*u=3*X) (k : ℝ) (low : Bool) {j : ℕ} (hj : j < 36) :
    widthTerm P y X B k low j =
      den P y B * (Hval low * (if low then 1-t/6 else 1)) *
        ((if j < 35 then mid t u j else 0) + tail t u k j) := by
  calc
    _ = pref P y X B low j * B * P^3 * (Hval low*(-9)^j / (j.factorial:ℝ)) *
        ((if j < 35 then mCoeff t j else 0) + tCoeff t k j) := by
      unfold widthTerm
      simp only [coeff]
      rw [ip_eq he, dp_eq he, ← he]
      unfold mCoeff tCoeff
      split <;> ring_nf!
    _ = _ := by
      rw [basis ht he hx low (Hval low) hj, mul_assoc (den _ _ _ * _), mul_add, tail_eq ht u k hj]
      by_cases hjt : j < 35
      · rw [ite_eq_left hjt, ite_eq_left hjt, mid_eq ht u hj]
      · rw [ite_eq_right hjt, ite_eq_right hjt, mul_zero]

theorem width_eq {t u P y X B : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/72))
    (_hp : 0 < P) (_hb : 0 < B) (he : P*t=2*y) (hx : B*u=3*X)
    (k : ℝ) (low : Bool) :
    (∑ j ∈ range 36, widthTerm P y X B k low j) =
      den P y B * truncatedWidth t u k (Hval low * (if low then 1-t/6 else 1)) := by
  let h := Hval low * (if low then 1-t/6 else 1)
  have heq : ∑ j ∈ range 36, widthTerm P y X B k low j =
      ∑ j ∈ range 36, den P y B * h * ((if j < 35 then mid t u j else 0) + tail t u k j) :=
    sum_congr rfl fun j hj => widthTerm_eq ht he hx k low (mem_range.mp hj)
  have hm : (∑ j ∈ range 36, if j < 35 then mid t u j else 0) =
      ∑ j ∈ range 35, mid t u j := by
    rw [sum_range_succ, ite_eq_right (by omega : ¬ 35 < 35), add_zero]
    exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
  rw [heq, ← mul_sum, sum_add_distrib, hm]
  unfold truncatedWidth spread mid tail h
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring_nf

end ThresholdHC.Universal.Series.Grid
end
