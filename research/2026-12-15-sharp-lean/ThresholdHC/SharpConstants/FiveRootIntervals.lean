import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Outward rounded intervals for the five-flip equations

Each integer endpoint stands for a multiple of 10⁻²⁶. Division rounds the
lower endpoint down, and the negative of the upper endpoint down.
The only operation with a precondition is inversion of a positive interval.
-/
namespace ThresholdHC.SharpConstants.Five.Fixed.Enclosure

def scale : ℤ := 10^26

set_option genSizeOf false in
structure Box where
  lo : ℤ
  hi : ℤ

def Box.Holds (i : Box) (x : ℝ) : Prop := (i.lo:ℝ) ≤ x*scale ∧ x*scale ≤ (i.hi:ℝ)

def Box.int (n : ℤ) : Box := ⟨n*scale,n*scale⟩
def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

private def lower (a b : Box) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))

def Box.mul (a b : Box) : Box :=
  ⟨lower a b / scale, -(lower a.neg b / scale)⟩

def Box.inv (a : Box) : Box :=
  ⟨scale^2 / a.hi, - (-(scale^2) / a.lo)⟩

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

variable {x y : ℝ} {a b : Box}

theorem Box.Holds.int (n : ℤ) : (Box.int n).Holds n := by simp [Box.int, Box.Holds]

theorem Box.Holds.neg (ha : a.Holds x) : a.neg.Holds (-x) := by
  simpa [Box.neg,Box.Holds] using And.intro ha.2 ha.1

theorem Box.Holds.add (ha : a.Holds x) (hb : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Box.add,Box.Holds,Int.cast_add,add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

private theorem floor_le (a b : ℤ) (hb : 0 < b) :
    (↑(a / b) : ℝ) * b ≤ a := by
  exact_mod_cast Int.ediv_mul_le a hb.ne'

private theorem lower_le (ha : a.Holds x) (hb : b.Holds y) :
    (↑(lower a b / scale) : ℝ) ≤ x*y*scale := by
  apply (mul_le_mul_iff_left₀ scale_pos).mp
  refine (floor_le _ _ (by norm_num [scale])).trans ?_
  rw [show x*y*scale*scale = (x*scale)*(y*scale) by ring]
  simp only [lower,Int.cast_min,Int.cast_mul]
  rcases le_total 0 (y*scale) with hy|hy
  · apply min_le_of_left_le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha.1 hy)
    rcases le_total 0 (a.lo:ℝ) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hb.1 h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hb.2 h)
  · apply min_le_of_right_le
    refine le_trans ?_ (mul_le_mul_of_nonpos_right ha.2 hy)
    rcases le_total 0 (a.hi:ℝ) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hb.1 h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left hb.2 h)

theorem Box.Holds.mul (ha : a.Holds x) (hb : b.Holds y) : (a.mul b).Holds (x*y) := by
  refine ⟨lower_le ha hb,?_⟩
  have hh := lower_le ha.neg hb
  rw [neg_mul,neg_mul] at hh
  simpa [Box.mul] using neg_le_neg hh

theorem Box.Holds.inv (ha : a.Holds x) (hp : 0 < a.lo) : a.inv.Holds x⁻¹ := by
  have hl : (0:ℝ) < a.lo := by exact_mod_cast hp
  have hx : 0 < x := pos_of_mul_pos_left (hl.trans_le ha.1) scale_pos.le
  have hh : (0:ℝ) < a.hi := hl.trans_le (ha.1.trans ha.2)
  have he : x⁻¹ * (scale:ℝ) * (x*scale) = (scale:ℝ)^2 := by field_simp
  have hu := floor_le (scale^2) a.hi (by exact_mod_cast hh)
  have hd := floor_le (-(scale^2)) a.lo hp
  simp only [Int.cast_neg,Int.cast_pow] at hu hd
  refine ⟨(mul_le_mul_iff_left₀ hh).mp (hu.trans ?_),?_⟩
  · rw [← he]
    exact mul_le_mul_of_nonneg_left ha.2 (mul_nonneg (inv_nonneg.mpr hx.le) scale_pos.le)
  · simp only [Box.inv,Int.cast_neg]
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [neg_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ha.1 (mul_nonneg (inv_nonneg.mpr hx.le) scale_pos.le)) ?_
    rw [he]
    simpa using neg_le_neg hd

end ThresholdHC.SharpConstants.Five.Fixed.Enclosure
