import ThresholdHC.Revisits.CapTape
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Pointwise bounds at the adaptive leaves

Bernoulli's inequality turns the two mixed likelihoods into an
estimate depending only on the total number of flips. A shift in
the common component costs at most one factor per flip.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open Finset

private theorem mass_pow {m : ℕ} {x : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ mass x ^ 125 := by
  rw [mass, ← prod_pow]
  refine prod_le_prod₀ (fun i _ => hx i) fun i _ => ?_
  have h : -1 ≤ mix (x i) := le_trans (by norm_num) (mix_pos (hx i)).le
  refine le_trans ?_ (one_add_mul_sub_le_pow h 125)
  unfold mix
  push_cast
  linarith

theorem mass_product {m : ℕ} {a : Fin m → ℕ} {r : ℝ} {x y : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i * y i = (1-r^2)^(a i))
    (hs : ∑ i, a i = m) (hr : (0.957:ℝ)^250 ≤ (1-r^2)^m) :
    (0.957:ℝ)^2 ≤ mass x * mass y := by
  have hp := mul_pos (mass_pos hx) (mass_pos hy)
  apply (pow_le_pow_iff_left₀ (sq_nonneg _) hp.le (by decide : (125:ℕ) ≠ 0)).mp
  calc
    _ = (0.957:ℝ)^250 := by rw [← pow_mul]
    _ ≤ (1-r^2)^m := hr
    _ = (∏ i, x i) * (∏ i, y i) := by
      rw [← prod_mul_distrib]
      simp_rw [hxy, prod_pow_eq_pow_sum, hs]
    _ ≤ mass x ^ 125 * mass y ^ 125 :=
      mul_le_mul (mass_pow hx) (mass_pow hy) (prod_nonneg fun i _ => hy i)
        (pow_nonneg (mass_pos hx).le _)
    _ = _ := (mul_pow _ _ _).symm

def shifted {m : ℕ} (x u : Fin m → ℝ) := ∏ i, ((124 * u i + x i)/125)

theorem shifted_ge {m : ℕ} {a : Fin m → ℕ} {η : ℝ} {x u : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, (1-η)^(a i) ≤ u i)
    (hs : ∑ i, a i = m) (he : 0 ≤ η) (he' : η ≤ 1) :
    (1-η)^m * mass x ≤ shifted x u := by
  have hh : (1-η)^m = ∏ i, (1-η)^(a i) := by rw [prod_pow_eq_pow_sum, hs]
  rw [hh, mass, ← prod_mul_distrib, shifted]
  have hn := sub_nonneg.mpr he'
  refine prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg hn _) (mix_pos (hx i)).le)
    fun i _ => ?_
  have ht : (1-η)^(a i) ≤ 1 := pow_le_one₀ hn (by linarith)
  unfold mix
  linarith only [hu i, mul_le_mul_of_nonneg_right ht (hx i)]

end ThresholdHC.Revisits.Envelope
