import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic potential for a capped likelihood process

The auxiliary squared deviation pays for the excess one-step variance.
The opposite drifts also admit a lower bound for their mixed product.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope

def mix (x : ℝ) := 1-1/125 + x/125
def pot (w x : ℝ) := mix x ^2 + (w-1)*(x-1)^2/125^2

theorem pot_ge {x w : ℝ} (hw : 1 ≤ w) : mix x ^ 2 ≤ pot w x := by
  unfold pot
  have : 0 ≤ w-1 := sub_nonneg.mpr hw
  exact le_add_of_nonneg_right (by positivity)

theorem pot_one (w : ℝ) : pot w 1 = 1 := by
  unfold pot mix
  ring

theorem mix_pos {x : ℝ} (hx : 0 ≤ x) : 0 < mix x := by
  unfold mix
  linarith

private theorem reserve {v : ℝ} (hv : 1 ≤ v) (x : ℝ) :
    (8-v)*(v*x^2 - 8*(mix x)^2) ≤ 8*v*(x-1)^2 := by
  have hv' : 0 ≤ v := by linarith
  apply sub_nonneg.mp
  rw [show 8*v*(x-1)^2 - (8-v)*(v*x^2 - 8*(mix x)^2) =
    (8*mix x-v*x)^2 + 8*v*(249/125^2)*(x-1)^2 by unfold mix; ring]
  positivity

theorem pot_step {r w v x : ℝ} (hv : 1 ≤ v) (hu : v < 8)
    (hs : v*8*r^2 ≤ (w-v)*(8-v)) (_hx : 0 ≤ x) :
    (pot v (x*(1+r)) + pot v (x*(1-r))) / 2 ≤ (1+8*r^2/125^2) * pot w x := by
  have hd := sub_pos.mpr hu
  have hv' : 0 ≤ v := by linarith
  have hw : 1 ≤ w := by
    have hh : 0 ≤ (w-v)*(8-v) := (show 0 ≤ v*8*r^2 by positivity).trans hs
    exact hv.trans (sub_nonneg.mp (nonneg_of_mul_nonneg_left hh hd))
  have h : (v*x^2 - 8*(mix x)^2)*r^2 ≤ (w-v)*(x-1)^2 := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ = (8-v)*(v*x^2 - 8*(mix x)^2)*r^2 := by ring
      _ ≤ 8*v*(x-1)^2*r^2 := mul_le_mul_of_nonneg_right (reserve hv x) (sq_nonneg _)
      _ = v*8*r^2*(x-1)^2 := by ring
      _ ≤ (w-v)*(8-v)*(x-1)^2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by ring
  have h' := mul_le_mul_of_nonneg_left (pot_ge (x:=x) hw) (show 0 ≤ 8*r^2 by positivity)
  have he : (pot v (x*(1+r)) + pot v (x*(1-r))) / 2 =
      pot w x + (v*x^2*r^2-(w-v)*(x-1)^2)/125^2 := by
    unfold pot mix
    ring
  rw [he]
  linarith only [h,h']

private theorem mix_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x*y ≤ 1) :
    x*y ≤ mix x * mix y := by
  apply sub_nonneg.mp
  have ht := sub_nonneg.mpr hxy
  rw [show mix x * mix y - x*y =
    ((124^2 + 62*(x+y))*(1-x*y) + 62*(x*(y-1)^2 + y*(x-1)^2))/125^2 by
      unfold mix
      ring]
  positivity

theorem cross_step {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x*y ≤ 1) :
    (1-r^2/125^2)*(mix x * mix y) ≤
      (mix (x*(1+r)) * mix (y*(1-r)) + mix (x*(1-r)) * mix (y*(1+r)))/2 := by
  calc
    _ = mix x * mix y - r^2/125^2*(mix x * mix y) := by ring
    _ ≤ mix x * mix y - r^2/125^2*(x*y) := sub_le_sub_left
      (mul_le_mul_of_nonneg_left (mix_product hx hy hxy) (by positivity)) _
    _ = _ := by unfold mix; ring

end ThresholdHC.Revisits.Envelope
