import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric scales for an R-round protocol

Using a common parameter u makes every exponent a natural number.
The lower bound uses the thresholds t. The upper bound uses the
unrounded sampling depths n.
-/

noncomputable section
namespace ThresholdHC.Batches.Scale

def e (R j : ℕ) := 2^R - 2^(R-j)
def δ (R : ℕ) (u : ℝ) := u^(2^R-1 : ℕ)
def v (R : ℕ) (u : ℝ) (j : ℕ) := u^(e R j)
def t (R : ℕ) (u : ℝ) (j : ℕ) := if j = 0 then 1 else v R u j / 4^(R-j)
def n (R : ℕ) (u : ℝ) (j : ℕ) := 1 / (4^(R-j) * v R u j ^ 2)

variable {R j : ℕ} {u : ℝ}

private theorem sub_step (hj : j < R) : R-j = R-(j+1)+1 := by omega

private theorem scale_pow (hj : j < R) :
    (2:ℕ)^(R-j) = 2^(R-(j+1))*2 := by rw [← pow_succ, ← sub_step hj]

theorem e_step (hj : j < R) : 2*e R (j+1) = 2^R + e R j := by
  have hh : (2:ℕ)^(R-j) ≤ 2^R :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.sub_le R j)
  have := scale_pow hj
  unfold e
  omega

theorem e_incr (hj : j < R) : e R j + 1 ≤ e R (j+1) := by
  have hh : (2:ℕ)^(R-j) ≤ 2^R :=
    pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (Nat.sub_le R j)
  have hp : (0:ℕ) < 2^(R-(j+1)) := by positivity
  have := scale_pow hj
  unfold e
  omega

theorem δ_pos (R : ℕ) (hu : 0 < u) : 0 < δ R u := pow_pos hu _

theorem δ_mul (R : ℕ) (u : ℝ) : δ R u * u = u^(2^R : ℕ) := by
  have hh : (1:ℕ) ≤ 2^R := by exact Nat.succ_le_of_lt (by positivity)
  rw [δ, ← pow_succ, Nat.sub_add_cancel hh]

theorem v_pos (R : ℕ) (hu : 0 < u) (j : ℕ) : 0 < v R u j := pow_pos hu _

theorem v_first (R : ℕ) (u : ℝ) : v R u 0 = 1 := by simp [v,e]

theorem v_last (R : ℕ) (u : ℝ) : v R u R = δ R u := by simp [v,e,δ]

theorem v_step (u : ℝ) (hj : j < R) : v R u (j+1)^2 = u^(2^R : ℕ)*v R u j := by
  unfold v
  rw [← pow_mul, Nat.mul_comm, e_step hj, pow_add]

theorem t_first (R : ℕ) (u : ℝ) : t R u 0 = 1 := by simp [t]

theorem t_last (R : ℕ) (u : ℝ) : t R u R = δ R u := by
  cases R with
  | zero => simp [t,δ]
  | succ R => simp [t,v_last]

theorem t_pos (R : ℕ) (hu : 0 < u) (j : ℕ) : 0 < t R u j := by
  unfold t
  split
  · exact one_pos
  · exact div_pos (v_pos R hu j) (by positivity)

private theorem t_lower (R : ℕ) (u : ℝ) (j : ℕ) : v R u j / 4^(R-j) ≤ t R u j := by
  unfold t
  split
  next hj =>
    subst j
    rw [v_first, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  next => exact le_rfl

private theorem t_succ (R : ℕ) (u : ℝ) (j : ℕ) :
    t R u (j+1) = v R u (j+1)/4^(R-(j+1)) := by simp [t]

theorem t_next_le (hu : 0 < u) (hu' : u ≤ 1/4) (hj : j < R) :
    t R u (j+1) ≤ t R u j := by
  have hm : v R u (j+1) ≤ v R u j * u := by
    unfold v
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hu.le (by linarith) (e_incr hj)
  have hs : v R u (j+1)*4 ≤ v R u j := by
    linarith only [hm, mul_le_mul_of_nonneg_left hu' (v_pos R hu j).le]
  refine le_trans ?_ (t_lower R u j)
  rw [t_succ, sub_step hj, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = v R u (j+1)*4*4^(R-(j+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

theorem t_anti (hu : 0 < u) (hu' : u ≤ 1/4) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ R) :
    t R u j ≤ t R u i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (t_next_le hu hu' hj).trans (ih (by omega))

private theorem weight_sq (k : ℕ) : ((2:ℝ)^k)^2 = 4^k := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem t_step (hu : 0 < u) (hj : j < R) :
    ((2:ℝ)^(R-1-j))^2 * t R u (j+1)^2 ≤ 4*u^(2^R : ℕ)*t R u j := by
  rw [show R-1-j=R-(j+1) by omega, weight_sq, t_succ, div_pow, v_step u hj]
  calc
    _ = 4*u^(2^R : ℕ)*(v R u j / 4^(R-j)) := by
      rw [sub_step hj, pow_succ (4:ℝ)]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (t_lower R u j) (by positivity)

theorem n_pos (R : ℕ) (hu : 0 < u) (j : ℕ) : 0 < n R u j := by
  have hv := v_pos R hu j
  unfold n
  positivity

theorem n_last (R : ℕ) (u : ℝ) : n R u R = 1/δ R u ^ 2 := by simp [n,v_last]

theorem n_step (hu : 0 < u) (hj : j < R) :
    2^(R-1-j)*δ R u*n R u (j+1)*(2^(R-j)*v R u j) = 2/u := by
  have hv := v_pos R hu j
  have hd := δ_pos R hu
  rw [n, v_step u hj, ← δ_mul, show R-1-j=R-(j+1) by omega, sub_step hj,
      pow_succ (2:ℝ) (R-(j+1)), ← weight_sq]
  field_simp

end ThresholdHC.Batches.Scale
