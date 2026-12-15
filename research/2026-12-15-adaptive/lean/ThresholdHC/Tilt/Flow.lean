import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local mass conservation under the tilted stopping rule

At depth j and balance s, weights are expressed in units of the original
surviving mass. H multiplies this mass and B multiplies the original
natural stopping mass. Both remain positive through the draw at the cap N.
-/

noncomputable section
namespace ThresholdHC.Tilt

def H (N j s : ℝ) : ℝ := 1 + (s^2+j)/(4*N)
def B (N j s : ℝ) : ℝ := 1 + (s^2-3*j)/(4*N)

def stop (N j s : ℝ) : ℝ :=
  s^2*(4*N+s^2-3*j) / (j^2*(4*N+s^2+j) + s^2*(4*N+s^2-3*j))

/-- The two incoming branches correspond to a head from balance s-1
and a tail from balance s+1. -/
def incoming (N j s : ℝ) : ℝ :=
  let i := (j+s)/2
  2*(i/j)^2*H N (j-1) (s-1) + 2*(1-i/j)^2*H N (j-1) (s+1)

theorem H_zero (N : ℝ) : H N 0 0 = 1 := by simp [H]

variable {N j : ℝ}

theorem H_pos (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) : 0 < H N j s := by
  have hj' : 0 < j := by linarith
  have hN' := hj'.trans_le hN
  unfold H
  positivity

theorem B_pos (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) : 0 < B N j s := by
  have hN' : 0 < N := by linarith
  unfold B
  field_simp
  linarith [sq_nonneg s]

theorem stop_mem (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) :
    stop N j s ∈ Set.Ico (0:ℝ) 1 := by
  have hj' : 0 < j := by linarith
  have hN' := hj'.trans_le hN
  have hu : 0 < 4*N+s^2-3*j := by linarith [sq_nonneg s]
  have hv : 0 < j^2*(4*N+s^2+j) := by positivity
  unfold stop
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The new natural stop is no more likely than the original one. -/
theorem stop_le_original (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) :
    stop N j s ≤ s^2/(j^2+s^2) := by
  have hj' : 0 < j := by linarith
  have hN' := hj'.trans_le hN
  have hu : 0 < 4*N+s^2-3*j := by linarith [sq_nonneg s]
  unfold stop
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ j^3*s^2 by positivity]

theorem incoming_eq (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) :
    incoming N j s = H N j s + s^2/j^2 * B N j s := by
  have hj' : 0 < j := by linarith
  have hN' := hj'.trans_le hN
  unfold incoming H B
  dsimp only
  field_simp
  ring

/-- Starting with the two incoming masses, the exact stopping lottery
produces the tilted survivor and natural-stop masses, respectively.
The original survivor mass w may be zero. -/
theorem flow_split (hj : 1 ≤ j) (hN : j ≤ N) (s w : ℝ) :
    w * incoming N j s * (1 - stop N j s) = w * H N j s ∧
    w * incoming N j s * stop N j s = w * (s^2/j^2) * B N j s := by
  have hj' : 0 < j := by linarith
  have hN' := hj'.trans_le hN
  have hu : 0 < 4*N+s^2-3*j := by linarith [sq_nonneg s]
  have he : incoming N j s * stop N j s = s^2/j^2 * B N j s := by
    rw [incoming_eq hj hN]
    unfold stop
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    unfold H B
    field_simp
    ring
  constructor
  · rw [mul_assoc, mul_sub, he, mul_one, incoming_eq hj hN, add_sub_cancel_right]
  · rw [mul_assoc, he, mul_assoc]

end ThresholdHC.Tilt
end
