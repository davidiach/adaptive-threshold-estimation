import ThresholdHC.Universal.SeriesRectangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interpolation of the two scaled risk inequalities

The quadratic-over-linear term is jointly convex. The second comparison
has an affine right side, so both inequalities survive interpolation of
the three coordinates k, x, y. An upper bound for y is enough at the
final positive point.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

private theorem between {a b z : ℝ} (h : a < b) (hz : z ∈ Set.Icc a b) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ z = r*a+(1-r)*b := by
  have hp := sub_pos.mpr h
  refine ⟨(b-z)/(b-a), div_nonneg (sub_nonneg.mpr hz.2) hp.le,
    (div_le_one hp).mpr (by linarith [hz.1]), ?_⟩
  field_simp
  ring

private theorem quadratic {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (x y : ℝ) :
    (r*x+(1-r)*y)^2 ≤ r*x^2 + (1-r)*y^2 := by
  linarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr')) (sq_nonneg (x-y))]

private theorem perspective {r a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : k = r*a+(1-r)*b) (x y : ℝ) :
    (r*x+(1-r)*y)^2/k ≤ r*(x^2/a) + (1-r)*(y^2/b) := by
  have hid : (r*(x^2/a) + (1-r)*(y^2/b))*k - (r*x+(1-r)*y)^2 =
      r*(1-r)*(b*x-a*y)^2/(a*b) := by
    rw [he]
    field_simp
    ring
  rw [div_le_iff₀ hk, ← sub_nonneg, hid]
  exact div_nonneg (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hr'))
    (sq_nonneg _)) (mul_pos ha hb).le

theorem Safe.mix {u a b k x y v w r : ℝ} (hs : Safe u a x y) (ht : Safe u b v w)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : k = r*a+(1-r)*b) :
    Safe u k (r*x+(1-r)*v) (r*y+(1-r)*w) := by
  have hh : (r*x+(1-r)*v)^2/4 + (r*y+(1-r)*w)^2/k ≤
      r*(x^2/4+y^2/a)+(1-r)*(v^2/4+w^2/b) := by
    linarith only [quadratic hr hr' x v, perspective ha hb hk hr hr' he y w]
  constructor
  · linarith only [hh, mul_le_mul_of_nonneg_left hs.1 hr,
      mul_le_mul_of_nonneg_left ht.1 (sub_nonneg.mpr hr')]
  · linarith only [he, mul_le_mul_of_nonneg_left hh (sq_nonneg u),
      mul_le_mul_of_nonneg_left hs.2 hr, mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hr')]

theorem Safe.reduce {u k x y v w : ℝ} (hs : Safe u k x y) (hk : 0 < k)
    (hx : v^2 ≤ x^2) (hw : 0 ≤ w) (hy : w ≤ y) : Safe u k v w := by
  have hl := add_le_add (div_le_div_of_nonneg_right hx (show (0:ℝ) ≤ 4 by norm_num))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw hy 2) hk.le)
  exact ⟨hl.trans hs.1, (mul_le_mul_of_nonneg_left hl (sq_nonneg u)).trans hs.2⟩

theorem Safe.test {u k x y : ℝ} (hs : Safe u k x y) (hk : 0 < k) :
    x^2/4+y^2/k ≤ 0.5055^2 ∧ k*u^2*(x^2/4+y^2/k) ≤ 0.5055^2 := by
  refine ⟨hs.1, ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hs.2 hk.le, sq_nonneg (k-16)]

private theorem at_height (h : Rectangle) {t u k z : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (hu : u ∈ Set.Icc (0:ℝ) 3)
    (hk : k = 16-1/9 ∨ k = 16+1/9) (hz : z ∈ Set.Icc (0.56418*(1-t/6)) 0.5642)
    {n : ℕ} (hn : n = 35 ∨ n = 36) :
    Safe u k (truncatedBias t u k z n) (truncatedWidth t u k z) := by
  obtain ⟨r, hr, hr', he⟩ := between (by linarith [ht.1] : 0.56418*(1-t/6) < 0.5642) hz
  have hs := h t ht u hu k hk _ (Or.inl rfl) n hn
  have hf := h t ht u hu k hk _ (Or.inr rfl) n hn
  have hp : 0 < k := by rcases hk with h|h <;> linarith
  have hi := hs.mix hf hp hp hp hr hr' (by ring)
  convert hi using 1
  · unfold truncatedBias signed
    rw [he]
    ring
  · unfold truncatedWidth
    rw [he]
    ring

private theorem spread_convex {r t k a b h C J G F H : ℝ}
    (hh : 0 ≤ h) (hH : 0 ≤ H) (hr : 0 ≤ r) (hr' : r ≤ 1) (he : k = r*a+(1-r)*b) :
    h*spread t k C J G F H ≤
      r*(h*spread t a C J G F H) + (1-r)*(h*spread t b C J G F H) := by
  have he' : correction k = r * correction a + (1-r) * correction b := by
    unfold correction
    rw [he]
    ring
  have h₀ := mul_le_mul_of_nonneg_right
    (quadratic hr hr' (correction a) (correction b)) (mul_nonneg hh hH)
  unfold spread
  rw [he']
  linarith only [h₀]

/-- At each t and u, the endpoint tests control the two bias truncations
and any nonnegative width below the specified upper envelope. -/
theorem interpolate (h : Rectangle) {t u k z y : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) (1/72)) (hu : u ∈ Set.Icc (0:ℝ) 3)
    (hk : k ∈ Set.Icc (16-1/9:ℝ) (16+1/9))
    (hz : z ∈ Set.Icc (0.56418*(1-t/6)) 0.5642)
    (hH : 0 ≤ ∑ j ∈ range 36, Hterm t (u^2) j)
    (hy : 0 ≤ y) (hy' : y ≤ truncatedWidth t u k z)
    {n : ℕ} (hn : n = 35 ∨ n = 36) :
    Safe u k (truncatedBias t u k z n) y := by
  have hz₀ : 0 ≤ z := by linarith [hz.1,ht.2]
  have hk₀ : 0 < k := by linarith [hk.1]
  obtain ⟨r, hr, hr', he⟩ := between (by norm_num : (16-1/9:ℝ)<16+1/9) hk
  have hs := at_height h ht hu (Or.inl rfl) hz hn
  have hf := at_height h ht hu (Or.inr rfl) hz hn
  have hi := hs.mix hf (by norm_num) (by norm_num) hk₀ hr hr' he
  refine hi.reduce hk₀ ?_ hy (hy'.trans (spread_convex hz₀ hH hr hr' he))
  apply le_of_eq
  congr 1
  unfold truncatedBias signed correction
  rw [he]
  ring

end ThresholdHC.Universal.Series
end
