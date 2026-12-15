import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signs for the pure-sign Gaussian kernel

The dot on a polynomial denotes the Euler operator t d/dt. The formulas
below record these polynomials explicitly. We prove the two algebraic
inequalities used in the single-crossing argument.
-/

noncomputable section
namespace ThresholdHC.Pure

def n (c t : ℝ) := c*t*(t^2+2*c*t+1)
def D (c t : ℝ) := (t+c)*(c*t^2+2*t+c)

def dotN (c t : ℝ) := c*t*(3*t^2+4*c*t+1)
def dotD (c t : ℝ) := 3*c*t^3+2*(2+c^2)*t^2+3*c*t
def dotDotN (c t : ℝ) := c*t*(9*t^2+8*c*t+1)
def dotDotD (c t : ℝ) := 9*c*t^3+4*(2+c^2)*t^2+3*c*t

def W (c t : ℝ) := n c t * D c t
def P (A c t : ℝ) :=
  D c t ^ 2 + A * (dotN c t * D c t - n c t * dotD c t - 2 * n c t ^ 2)
def dotW (c t : ℝ) := dotN c t * D c t + n c t * dotD c t
def dotP (A c t : ℝ) :=
  2 * D c t * dotD c t +
    A * (dotDotN c t * D c t - n c t * dotDotD c t - 4 * n c t * dotN c t)
def Q (A c t : ℝ) :=
  W c t ^ 2 - dotP A c t * W c t + P A c t * dotW c t

private def lowerP (c t : ℝ) :=
  -17*c^2*t^6 + 3.99*t^4 - 6*c*t^3 - 5*c^2*t^2 + 13*c^3*t + c^4

private def lowerQ (c t : ℝ) :=
  7*c*t^9 - 104*c^2*t^8 - 9*c*t^7 - 21*c^2*t^6

private theorem w_log {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) (hb : t ≤ 2) : W c t * Real.log t ≤ 0.009*t^4 := by
  have hw : 0 ≤ W c t := by unfold W n D; positivity
  have hl := Real.log_le_sub_one_of_pos ht
  by_cases h : t ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos hw (by linarith : Real.log t ≤ 0)).trans
      (by positivity)
  have he : 1 ≤ t := le_of_not_ge h
  have hc' : c ≤ 0.001*t := by linarith
  have hc'' : c*t ≤ 0.002 := by nlinarith
  have hs : 1 ≤ t^2 := by nlinarith
  have hn : n c t ≤ 2.01*c*t^3 := by
    calc
      n c t ≤ c*t*(2.01*t^2) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by ring
  have hd : D c t ≤ 2.01*t^2 := by
    calc
      D c t ≤ (1.001*t)*(2.003*t) := by
        apply mul_le_mul (by linarith : t+c ≤ 1.001*t) _ (by positivity) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hc'' ht.le]
      _ ≤ _ := by nlinarith [sq_nonneg t]
  have hw' : W c t ≤ (2.01*c*t^3)*(2.01*t^2) :=
    mul_le_mul hn hd (by unfold D; positivity) (by positivity)
  calc
    W c t * Real.log t ≤ W c t * 1 := mul_le_mul_of_nonneg_left (by linarith) hw
    _ ≤ (2.01*c*t^3)*(2.01*t^2) := by simpa using hw'
    _ = (2.01^2*(c*t))*t^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem quartic {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < 3.9*t^4 - 6*c*t^3 - 5*c^2*t^2 + 13*c^3*t + c^4 := by
  rcases le_total t c with h | h
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le h 2)
      (show 0 ≤ c*t by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ c^2*t by positivity)
    linarith [show 0 < t^4 by positivity, show 0 < c^3*t by positivity,
      show 0 < c^4 by positivity]
  · have hx : 0 ≤ t-c := sub_nonneg.mpr h
    rw [show 3.9*t^4 - 6*c*t^3 - 5*c^2*t^2 + 13*c^3*t + c^4 =
      3.9*(t-c)^4 + 9.6*c*(t-c)^3 + 0.4*c^2*(t-c)^2 +
      0.6*c^3*(t-c) + 6.9*c^4 by ring]
    positivity

private theorem small_aux {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) (hb : t ≤ 2) : 0 < lowerP c t - W c t * Real.log t := by
  have hct : c*t ≤ 0.002 := by nlinarith
  have hcs := pow_le_pow_left₀ (by positivity) hct 2
  have hs := mul_le_mul_of_nonneg_right hcs (show 0 ≤ t^4 by positivity)
  unfold lowerP
  linarith [w_log hc hu ht hb, quartic hc ht, show 0 < t^4 by positivity]

private theorem large_aux {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 2 ≤ t) : 0 < lowerQ c t := by
  have htc : 0 ≤ 0.001 - c := sub_nonneg.mpr hu
  have h : 0 ≤ t - 2 := sub_nonneg.mpr ht
  have hq : 0 < 7*t^3 - 104*c*t^2 - 9*t - 21*c := by
    rw [show 7*t^3 - 104*c*t^2 - 9*t - 21*c =
      7*(t-2)^3 + 41.896*(t-2)^2 + 74.584*(t-2) + 37.563 +
      (0.001-c)*(104*t^2+21) by ring]
    positivity
  have ht' : 0 < t := by linarith
  unfold lowerQ
  linarith only [mul_pos (show 0 < c*t^6 by positivity) hq]

-- Both polynomials are affine in A. At the two endpoints, separate terms
-- containing the nonnegative factor 1-1000*c² before applying positivity.
set_option maxHeartbeats 1600000
section

private theorem P_at_7 {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) : lowerP c t ≤ P 7 c t := by
  have hz : 0 ≤ 1-1000*c^2 := by nlinarith
  apply sub_nonneg.mp
  rw [show P 7 c t - lowerP c t =
      4*c^2*t^2 + 30*c^4*t^2 + 4*c*t^3 + 8*c^3*t^3 + (1/100)*t^4 +
      (1989/200)*c^2*t^4 + (17939/1000)*c*t^5 + 4*c^2*t^6 +
      (1-1000*c^2)*((11/200)*c^2*t^4 + (61/1000)*c*t^5) by
      unfold P dotN dotD n D lowerP
      ring]
  positivity

private theorem Q_at_7 {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) : lowerQ c t ≤ Q 7 c t := by
  have hz : 0 ≤ 1-1000*c^2 := by nlinarith
  apply sub_nonneg.mp
  rw [show Q 7 c t - lowerQ c t =
      1*c^7*t + 7*c^6*t^2 + 4*c^8*t^2 + 52*c^5*t^3 + 24*c^7*t^3 + 69*c^4*t^4 +
      252*c^6*t^4 + 12*c^8*t^4 + 4*c^3*t^5 + 396*c^5*t^5 + 518*c^7*t^5 +
      1*c^2*t^6 + 24*c^4*t^6 + 1286*c^6*t^6 + 348*c^8*t^6 + (101/125)*c*t^7 +
      996*c^5*t^7 + 1136*c^7*t^7 + 32*c^2*t^8 + 242*c^4*t^8 + 1332*c^6*t^8 +
      4*c^8*t^8 + (249/250)*c*t^9 + (779969/1000)*c^5*t^9 + 12*c^2*t^10 +
      (51191/200)*c^4*t^10 + (5998/125)*c^3*t^11 + 1*c^4*t^12 +
      (1-1000*c^2)*((24/125)*c*t^7 + (1/250)*c*t^9 + (31/1000)*c^5*t^9 + (9/200)*c^4*t^10 +
      (2/125)*c^3*t^11) by
      unfold Q dotP W dotW P dotDotN dotDotD dotN dotD n D lowerQ
      ring]
  positivity

private theorem P_at_9 {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) : lowerP c t ≤ P 9 c t := by
  have hz : 0 ≤ 1-1000*c^2 := by nlinarith
  apply sub_nonneg.mp
  rw [show P 9 c t - lowerP c t =
      2*c^3*t + 38*c^4*t^2 + 8*c^3*t^3 + (1/100)*t^4 + (9929/1000)*c^2*t^4 +
      (21921/1000)*c*t^5 +
      (1-1000*c^2)*((71/1000)*c^2*t^4 + (79/1000)*c*t^5) by
      unfold P dotN dotD n D lowerP
      ring]
  positivity

private theorem Q_at_9 {c t : ℝ} (hc : 0 < c) (hu : c ≤ 0.001)
    (ht : 0 < t) : lowerQ c t ≤ Q 9 c t := by
  have hz : 0 ≤ 1-1000*c^2 := by nlinarith
  apply sub_nonneg.mp
  rw [show Q 9 c t - lowerQ c t =
      1*c^7*t + 7*c^6*t^2 + 4*c^8*t^2 + 62*c^5*t^3 + 20*c^7*t^3 + 85*c^4*t^4 +
      284*c^6*t^4 + 12*c^8*t^4 + 8*c^3*t^5 + 436*c^5*t^5 + 642*c^7*t^5 +
      (24/25)*c^2*t^6 + 1590*c^6*t^6 + 444*c^8*t^6 + (179/250)*c*t^7 +
      1200*c^5*t^7 + 1444*c^7*t^7 + 258*c^4*t^8 + 1684*c^6*t^8 + 4*c^8*t^8 +
      (122/125)*c*t^9 + (979957/1000)*c^5*t^9 + 12*c^2*t^10 +
      (319939/1000)*c^4*t^10 + (29989/500)*c^3*t^11 + 1*c^4*t^12 +
      (1-1000*c^2)*((1/25)*c^2*t^6 + (71/250)*c*t^7 + (3/125)*c*t^9 + (43/1000)*c^5*t^9 +
      (61/1000)*c^4*t^10 + (11/500)*c^3*t^11) by
      unfold Q dotP W dotW P dotDotN dotDotD dotN dotD n D lowerQ
      ring]
  positivity

end

/-- On the lower interval the numerator has strictly positive sign. -/
theorem small_positive {A c t : ℝ} (ha : 7 ≤ A) (hb : A ≤ 9)
    (hc : 0 < c) (hu : c ≤ 0.001) (ht : 0 < t) (hs : t ≤ 2) :
    0 < P A c t - W c t * Real.log t := by
  have h₇ := mul_le_mul_of_nonneg_left (P_at_7 hc hu ht) (sub_nonneg.mpr hb)
  have h₉ := mul_le_mul_of_nonneg_left (P_at_9 hc hu ht) (sub_nonneg.mpr ha)
  have hl := small_aux hc hu ht hs
  unfold P at *
  linarith

/-- On the upper interval the polynomial controlling the negative
derivative is strictly positive. -/
theorem large_positive {A c t : ℝ} (ha : 7 ≤ A) (hb : A ≤ 9)
    (hc : 0 < c) (hu : c ≤ 0.001) (ht : 2 ≤ t) :
    0 < Q A c t := by
  have ht' : 0 < t := by linarith
  have h₇ := mul_le_mul_of_nonneg_left (Q_at_7 hc hu ht') (sub_nonneg.mpr hb)
  have h₉ := mul_le_mul_of_nonneg_left (Q_at_9 hc hu ht') (sub_nonneg.mpr ha)
  have hl := large_aux hc hu ht
  unfold Q dotP P at *
  linarith

end ThresholdHC.Pure
