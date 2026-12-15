import ThresholdHC.Tilt.Age
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing tilted survival to the fair tilted law

Normalize ordinary survival at each time by the corresponding fair
survival. The resulting recurrence has coefficient alpha. Tilting
adds a correction with coefficient C. Its growth is small enough to
preserve the monotonicity of the survival ratio through the cap.
-/
noncomputable section
namespace ThresholdHC.Tilt

def alpha (j : ℝ) := 4*(j-1)^2/((2*j-1)*(2*j-3))

private def factor (j : ℝ) := 2*j/(2*j-1)

private def denom (N j : ℝ) := 4*N+j+j^2/(2*j-1)

private def rate (N j : ℝ) := alpha j * factor j / denom N j

/-- The factor 1/4 of the tilt is cleared from the numerator and denominator. -/
def C (N j : ℝ) := j^2 * rate N j

section Coefficients
variable {N j : ℝ}

theorem alpha_nonneg (hj : 2 ≤ j) : 0 ≤ alpha j := by
  have ha : 0 < 2*j-1 := by linarith
  have hb : 0 < 2*j-3 := by linarith
  unfold alpha
  positivity

private theorem alpha_eq (hj : 2 ≤ j) :
    alpha j = 1+1/((2*j-1)*(2*j-3)) := by
  have ha : 0 < 2*j-1 := by linarith
  have hb : 0 < 2*j-3 := by linarith
  unfold alpha
  conv_rhs =>
    lhs
    rw [← div_self (mul_pos ha hb).ne']
  rw [← add_div]
  congr 1
  ring

private theorem alpha_decr (hj : 2 ≤ j) : alpha (j+1) ≤ alpha j := by
  rw [alpha_eq (by linarith : 2 ≤ j+1), alpha_eq hj]
  exact add_le_add_right (one_div_le_one_div_of_le
    (mul_pos (by linarith) (by linarith)) (by nlinarith)) _

private theorem factor_pos (hj : 2 ≤ j) : 0 < factor j :=
  div_pos (by linarith) (by linarith)

private theorem factor_decr (hj : 2 ≤ j) : factor (j+1) ≤ factor j := by
  unfold factor
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem denom_pos (hn : 0 < N) (hj : 2 ≤ j) : 0 < denom N j :=
  add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by linarith))

private theorem denom_incr (N : ℝ) (hj : 2 ≤ j) : denom N j ≤ denom N (j+1) := by
  unfold denom
  refine add_le_add (by linarith) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem rate_decr (hn : 0 < N) (hj : 2 ≤ j) : rate N (j+1) ≤ rate N j := by
  have hj' : 2 ≤ j+1 := by linarith
  unfold rate
  exact div_le_div₀
    (mul_nonneg (alpha_nonneg hj) (factor_pos hj).le)
    (mul_le_mul (alpha_decr hj) (factor_decr hj) (factor_pos hj').le (alpha_nonneg hj))
    (denom_pos hn hj) (denom_incr N hj)

theorem C_nonneg (hn : 0 < N) (hj : 2 ≤ j) : 0 ≤ C N j :=
  mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (alpha_nonneg hj)
    (factor_pos hj).le) (denom_pos hn hj).le)

theorem C_two (hn : 2 ≤ N) : C N 2 ≤ alpha 2 := by
  norm_num [C,rate,alpha,factor,denom]
  field_simp
  linarith

theorem C_step (hj : 2 ≤ j) (hn : j+1 ≤ N) : C N (j+1) - C N j ≤ alpha (j+1) := by
  have hj' : 2 ≤ j+1 := by linarith
  have hn' : 0 < N := by linarith
  have hu := mul_le_mul_of_nonneg_left (rate_decr hn' hj) (sq_nonneg j)
  calc
    _ ≤ (2*j+1) * rate N (j+1) := by unfold C; linarith only [hu]
    _ = alpha (j+1) * (2*(j+1)) / denom N (j+1) := by
      have hp : 0 < 2*(j+1)-1 := by linarith
      unfold rate factor
      rw [← mul_div_assoc]
      congr 1
      field_simp
      ring
    _ ≤ alpha (j+1) := by
      rw [div_le_iff₀ (denom_pos hn' hj')]
      refine mul_le_mul_of_nonneg_left ?_ (alpha_nonneg hj')
      unfold denom
      exact le_add_of_le_of_nonneg (by linarith) (div_nonneg (sq_nonneg _) (by linarith))

end Coefficients

def adjusted (N : ℕ) (d : ℝ) (r : ℕ → ℝ) (j : ℕ) :=
  if 2 ≤ j then r j + C N j*d^2*r (j-2) else r j

variable {N : ℕ} {d : ℝ} {r : ℕ → ℝ}

theorem ratio_step (h0 : r 0 = 1) (h1 : r 1 = 1)
    (hp : ∀ j ≤ N, 0 ≤ r j)
    (hr : ∀ j, 2 ≤ j → j ≤ N → r j = r (j-1)-alpha j*d^2*r (j-2))
    (j : ℕ) (hj : j < N) : adjusted N d r (j+1) ≤ adjusted N d r j := by
  have base (i : ℕ) (hi : i < N) : r (i+1) ≤ r i := by
    rcases Nat.eq_zero_or_pos i with rfl|h
    · simp [h0,h1]
    have hn : (2:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ i+1 by omega)
    rw [hr (i+1) (by omega) hi, Nat.add_sub_cancel]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (alpha_nonneg hn) (sq_nonneg _))
      (hp _ (by omega)))
  rcases Nat.eq_zero_or_pos j with rfl|h
  · simp [adjusted,h0,h1]
  by_cases hh : j = 1
  · subst j
    have hc := C_two (N:=(N:ℝ)) (by exact_mod_cast (show 2 ≤ N from hj))
    have hc' := mul_le_mul_of_nonneg_right hc (sq_nonneg d)
    have h2 := hr 2 le_rfl hj
    norm_num [adjusted,h0,h1] at h2 ⊢
    linarith only [hc',h2]
  have h2 : 2 ≤ j := by omega
  have h2' : 2 ≤ (j:ℝ) := by exact_mod_cast h2
  have hn : (j:ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N from hj)
  have hc := C_nonneg (N:=(N:ℝ)) (by linarith) h2'
  have hb : r (j-1) ≤ r (j-2) := by
    convert base (j-2) (by omega) using 2
    omega
  have hleft := mul_le_mul_of_nonneg_left hb (mul_nonneg hc (sq_nonneg d))
  have hright := mul_le_mul_of_nonneg_right (C_step h2' hn)
    (mul_nonneg (sq_nonneg d) (hp (j-1) (by omega)))
  unfold adjusted
  rw [ite_eq_left (by omega : 2 ≤ j+1), ite_eq_left h2, hr (j+1) (by omega) hj,
    Nat.add_sub_cancel, show j+1-2=j-1 by omega, Nat.cast_add, Nat.cast_one]
  linarith only [hleft,hright]

theorem ratio_antitone (h0 : r 0 = 1) (h1 : r 1 = 1)
    (hp : ∀ j ≤ N, 0 ≤ r j)
    (hr : ∀ j, 2 ≤ j → j ≤ N → r j = r (j-1)-alpha j*d^2*r (j-2))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    adjusted N d r j ≤ adjusted N d r i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (ratio_step h0 h1 hp hr k hj).trans (ih (by omega))

/-- Survival after the natural tilted draw, before forcing a stop at the cap. -/
def tiltedSurvival (g : ℕ → ℝ) (N j : ℕ) :=
  g j + ((j:ℝ)*g j+(j:ℝ)^2*(g (j-1)-g j))/(4*(N:ℝ))

private theorem correction_eq {n j : ℝ} (hn : 0 < n) (hj : 2 ≤ j) (b x y d : ℝ) :
    b*x + (j*(b*x) + j^2*(b*factor j*(x+alpha j*d^2*y)-b*x))/(4*n) =
    b*(1+(j+j^2/(2*j-1))/(4*n)) * (x+C n j*d^2*y) := by
  have hc : C n j * denom n j = j^2 * alpha j * factor j := by
    unfold C rate
    rw [mul_assoc, div_mul_cancel₀ _ (denom_pos hn hj).ne', mul_assoc]
  have he : 1+(j+j^2/(2*j-1))/(4*n) = denom n j/(4*n) := by
    unfold denom
    field_simp
    ring
  rw [he]
  calc
    _ = b * (denom n j*x + j^2 * alpha j * factor j*d^2*y)/(4*n) := by
      have hh : 0 < 2*j-1 := by linarith
      have hh' : factor j = 1+1/(2*j-1) := by
        unfold factor
        field_simp [hh.ne']
        ring
      rw [hh',denom]
      field_simp
      ring
    _ = _ := by rw [← hc]; ring

variable {b : ℕ → ℝ}

private theorem prev_eq (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j)
    {j : ℕ} (hj : 2 ≤ j) : b (j-1) = b j * factor j := by
  have h := hrec (j-1)
  have he : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at h
  rw [factor, ← mul_div_assoc, eq_div_iff (by linarith : 2*(j:ℝ)-1 ≠ 0)]
  linarith only [h]

theorem adjusted_identity (hN : 0 < N)
    (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j)
    (h0 : r 0 = 1) (h1 : r 1 = 1)
    (hr : ∀ j, 2 ≤ j → j ≤ N → r j = r (j-1)-alpha j*d^2*r (j-2))
    (j : ℕ) (hj : j ≤ N) :
    tiltedSurvival (fun k => b k*r k) N j = fairTilt b N j * adjusted N d r j := by
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · simp [tiltedSurvival, fairTilt, adjusted]
  by_cases hh : j = 1
  · subst j
    have hh := hrec 0
    norm_num at hh
    norm_num [tiltedSurvival, fairTilt, adjusted, h0, h1, ← hh]
    ring
  have h2 : 2 ≤ j := by omega
  have hprev : r (j-1) = r j+alpha j*d^2*r (j-2) := by linarith only [hr j h2 hj]
  dsimp only [tiltedSurvival,fairTilt,adjusted]
  rw [ite_eq_left h2, prev_eq hrec h2, hprev]
  exact correction_eq (by exact_mod_cast hN) (by exact_mod_cast h2) _ _ _ _

/-- Pairwise comparison for the unnormalized stationary age weights. -/
theorem tilt_pair (hb : ∀ j < N, 0 < b j)
    (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j)
    (h0 : r 0 = 1) (h1 : r 1 = 1) (hp : ∀ j ≤ N, 0 ≤ r j)
    (hr : ∀ j, 2 ≤ j → j ≤ N → r j = r (j-1)-alpha j*d^2*r (j-2))
    (i j : ℕ) (hij : i ≤ j) (hj : j < N) :
    tiltedSurvival (fun k => b k*r k) N j * fairTilt b N i ≤
      tiltedSurvival (fun k => b k*r k) N i * fairTilt b N j := by
  have hi := lt_of_le_of_lt hij hj
  have hn := Nat.zero_lt_of_lt hj
  rw [adjusted_identity hn hrec h0 h1 hr j hj.le,
      adjusted_identity hn hrec h0 h1 hr i hi.le]
  have h := mul_le_mul_of_nonneg_left (ratio_antitone h0 h1 hp hr hij hj.le)
    (mul_nonneg (fairTilt_pos hn (hb i hi)).le (fairTilt_pos hn (hb j hj)).le)
  linarith only [h]

end ThresholdHC.Tilt
