import ThresholdHC.Universal.LikelihoodDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar likelihood estimates on a surviving call

Pairing a word with the word obtained by swapping heads and tails
keeps the mixed moments exact. A correction linear in the second
moment is discarded only after averaging over all surviving paths.
-/
noncomputable section
namespace ThresholdHC.Universal.Likelihood
open Finset

def center : Test := fun x y => ((x-y)/2)^2

def cross : Test := fun x y => x*y

def scale (r : ℝ) : ℝ := r^2/100

def beforeFlip (P Q : ℝ) (f : Test) (x y : ℝ) : ℝ :=
  f (P * mix x) (Q * mix y)

def afterFlip (r P Q : ℝ) (f : Test) (x y : ℝ) : ℝ :=
  (f (P*mix (x*(1+r))) (Q*mix (y*(1-r))) +
   f (P*mix (x*(1-r))) (Q*mix (y*(1+r)))) / 2

def corr (H P Q : ℝ) : ℝ :=
  (1-50*H/41/100)*((P-Q)/2)^2 + P*Q/2

theorem corr_nonneg {H P Q : ℝ} (hH : H ≤ 82) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    0 ≤ corr H P Q :=
  add_nonneg (mul_nonneg (by linarith : 0 ≤ 1-50*H/41/100) (sq_nonneg _))
    (by positivity)

theorem mass_nonneg (n k : ℕ) : 0 ≤ mass n k := by unfold mass; positivity

theorem word_nonneg {r : ℝ} (hr : r^2 < 1) (n k : ℕ) : 0 ≤ word r n k := by
  have ha : 0 ≤ 1+r := by nlinarith [sq_nonneg (1+r)]
  have hb : 0 ≤ 1-r := by nlinarith [sq_nonneg (1-r)]
  exact mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)

theorem word_product (r : ℝ) {k n : ℕ} (hk : k ≤ n) :
    word r n k * word (-r) n k = (1-r^2)^n := by
  have ht : (1+r)*(1-r) = 1-r^2 := by ring
  unfold word
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_mul_mul_comm,
    ← mul_pow, ← mul_pow, mul_comm (1-r) (1+r), ht, ← pow_add, Nat.add_sub_of_le hk]

theorem word_product_le {r : ℝ} (hr : r^2 < 1) {k n : ℕ} (hk : k ≤ n) :
    word r n k * word (-r) n k ≤ 1 := by
  rw [word_product _ hk]
  exact pow_le_one₀ (by linarith) (by nlinarith)

theorem scale_nonneg (r : ℝ) : 0 ≤ scale r := by unfold scale; positivity

private theorem mix_product_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x*y ≤ 1) :
    x*y ≤ mix x * mix y ∧
    (1+x*y)/2 ≤ (3*(mix x * mix y)+x*y)/4 := by
  have hp : x*y ≤ (x+y)/2 := by
    by_contra! h
    have hh := mul_self_lt_mul_self (by positivity : 0 ≤ (x+y)/2) h
    nlinarith [sq_nonneg (x-y), mul_le_mul_of_nonneg_left ht (mul_nonneg hx hy)]
  unfold mix
  constructor <;> linarith

theorem cross_le {P Q x y : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x*y ≤ 1) :
    P*Q*(x*y) ≤ beforeFlip P Q cross x y := by
  unfold beforeFlip cross
  rw [mul_mul_mul_comm P (mix x)]
  exact mul_le_mul_of_nonneg_left (mix_product_bounds hx hy ht).1 (mul_nonneg hp hq)

theorem cross_eq (r P Q x y : ℝ) :
    afterFlip r P Q cross x y = beforeFlip P Q cross x y - scale r*(P*Q*(x*y)) := by
  unfold afterFlip beforeFlip cross mix scale
  ring

private theorem center_increment (r P Q x y : ℝ) :
    afterFlip r P Q center x y =
      beforeFlip P Q center x y + scale r * ((P*x + Q*y)/2)^2 := by
  unfold afterFlip beforeFlip center mix scale
  ring

private theorem pair_main {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x*y ≤ 1)
    (hH : 1 ≤ H) :
    ((x^2 + y^2)/2 + x*y)/2 ≤
      H*((3*(mix x*mix y) + x*y)/4) + ((x^2 + y^2)/2-H)/2 := by
  linarith only [mul_le_mul_of_nonneg_left (mix_product_bounds hx hy ht).2
    (by linarith : 0 ≤ H), mul_le_mul_of_nonneg_right hH (mul_nonneg hx hy)]

private theorem pair_diagonal {x y H : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hH : 1 ≤ H) :
    (x^2+y^2)/2 ≤ 50*H/41*((mix x^2+mix y^2)/2) +
      (1-50*H/41/100)*((x^2+y^2)/2-H) := by
  have hn : 0 ≤ H := by linarith
  unfold mix
  linarith only [mul_le_mul_of_nonneg_left hH hn, mul_nonneg hn hx, mul_nonneg hn hy]

private theorem pair_bound {P Q x y H : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x*y ≤ 1) (hH : 1 ≤ H) :
    ((P*x+Q*y)/2)^2 + ((P*y+Q*x)/2)^2 ≤
    50*H/41 * (beforeFlip P Q center x y + beforeFlip P Q center y x) +
    H * ((3*(beforeFlip P Q cross x y + beforeFlip P Q cross y x) +
      P*Q*(x*y) + P*Q*(y*x))/4) + corr H P Q * ((x^2-H)+(y^2-H)) := by
  have hu := mul_le_mul_of_nonneg_left (pair_main hx hy ht hH) (mul_nonneg hp hq)
  have hv := mul_le_mul_of_nonneg_left (pair_diagonal hx hy hH) (sq_nonneg ((P-Q)/2))
  have hs : 0 ≤ 50*H/41 * (P*Q) * (mix x - mix y)^2 := by
    have := show 0 ≤ H by linarith
    positivity
  unfold beforeFlip center cross corr
  linarith only [hu,hv,hs]

def allowance (r P Q H x y : ℝ) : ℝ :=
  (1+50*H/41 * scale r) * beforeFlip P Q center x y +
    H * scale r * ((3*beforeFlip P Q cross x y + P*Q*(x*y))/4) +
    scale r * corr H P Q * (x^2-H)

theorem local_bound {r P Q x y H : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : x*y ≤ 1) (hH : 1 ≤ H) :
    afterFlip r P Q center x y + afterFlip r P Q center y x ≤
      allowance r P Q H x y + allowance r P Q H y x := by
  rw [center_increment,center_increment]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_left (pair_bound hp hq hx hy ht hH) (scale_nonneg r)]

end ThresholdHC.Universal.Likelihood
