import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a discounted affinity bound to mean squared error

At a leaf, two squares compare the average of the two risks with an
affine expression in the likelihoods and the affinity witness. At each
internal node, the likelihoods average to their parent values and the
witness loses at most one factor of the discount.
-/
noncomputable section
namespace ThresholdHC.Revisits.Affinity

/-- Both experiments have the same four absolute gaps. -/
def modulus (B : ℝ) : ℝ :=
  (39582 * min 1 (1 / ((0.000000001 / 2) * Real.sqrt B)) +
     400 * min 1 (1 / ((0.178 / 2) * Real.sqrt B)) +
      15 * min 1 (1 / ((0.368 / 2) * Real.sqrt B)) +
       3 * min 1 (1 / ((0.460 / 2) * Real.sqrt B))) / 40000

def discount : ℝ := 0.999994396

def contrast : ℝ := 3997/4000

def slope : ℝ := contrast * discount^256 / 2

def cert (t : ℕ) (P Q H : ℝ) : ℝ :=
  slope * contrast * discount^t * H - slope^2*(P+Q)/2

private theorem slope_nonneg : 0 ≤ slope := by
  unfold slope contrast discount
  positivity

theorem leaf (z : ℝ) {P Q H : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hh : 0 ≤ H) (h : H^2 ≤ P*Q) :
    cert 0 P Q H ≤ (P*(z-39985/40000)^2 + Q*(z-15/40000)^2)/2 := by
  have he : H ≤ Real.sqrt P * Real.sqrt Q := by
    rw [← Real.sqrt_mul hp, Real.le_sqrt hh (mul_nonneg hp hq)]
    exact h
  have hs : 0 ≤ slope * contrast := mul_nonneg slope_nonneg (by unfold contrast; positivity)
  unfold cert
  rw [pow_zero, mul_one]
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left he hs) le_rfl) ?_
  rw [← Real.sq_sqrt hp, ← Real.sq_sqrt hq, Real.sqrt_sq (Real.sqrt_nonneg P),
    Real.sqrt_sq (Real.sqrt_nonneg Q)]
  unfold contrast
  linarith only [
    sq_nonneg (Real.sqrt P * (z-39985/40000) + slope * Real.sqrt Q),
    sq_nonneg (Real.sqrt Q * (z-15/40000) - slope * Real.sqrt P)]

theorem cert_step (t : ℕ) {P Q H P₁ Q₁ H₁ P₂ Q₂ H₂ : ℝ}
    (hp : (P₁+P₂)/2=P) (hq : (Q₂+Q₁)/2=Q) (hh : 0.999994396*H ≤ (H₁+H₂)/2) :
    cert (t+1) P Q H ≤ (cert t P₁ Q₁ H₁ + cert t P₂ Q₂ H₂)/2 := by
  have hs : 0 ≤ slope * contrast * discount^t := by
    have := slope_nonneg
    unfold contrast discount
    positivity
  change discount * H ≤ _ at hh
  unfold cert
  rw [pow_succ, ← hp, ← hq]
  linarith only [mul_le_mul_of_nonneg_left hh hs]

private theorem modulus_le {B : ℝ} (hb : 256 ≤ B) :
    modulus B ≤ 1305783239/1310080000 := by
  have hs : 16 ≤ Real.sqrt B :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; exact hb)
  have h (x : ℝ) (hx : 0 < x) :
      min 1 (1 / (x * Real.sqrt B)) ≤ 1 / (x * 16) :=
    (min_le_right _ _).trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hs hx.le))
  unfold modulus
  linarith only [
    min_le_left (1:ℝ) (1 / ((0.000000001 / 2) * Real.sqrt B)),
    h (0.178/2) (by norm_num), h (0.368/2) (by norm_num), h (0.460/2) (by norm_num)]

theorem root_bound {B : ℝ} (hb : 256 ≤ B) :
    (0.50055042 * modulus B)^2 < cert 256 1 1 1 := by
  have h : 0 ≤ modulus B := by unfold modulus; positivity
  have hl : (0.50055042:ℝ) * (1305783239/1310080000) < slope := by
    unfold slope contrast discount
    norm_num
  have hlt : 0.50055042 * modulus B < slope :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (modulus_le hb) (by norm_num)) hl
  have he : cert 256 1 1 1 = slope^2 := by unfold cert slope; ring
  rw [he]
  exact pow_lt_pow_left₀ hlt (by positivity) (by decide)

end ThresholdHC.Revisits.Affinity
end
