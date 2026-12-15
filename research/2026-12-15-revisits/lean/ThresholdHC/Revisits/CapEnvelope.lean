import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An envelope for capped calls

The potential `F` measures accumulated squared drift. Its tangent bound
controls the discrete update without rounding any of the weights.
-/

namespace ThresholdHC.Revisits.Envelope

private noncomputable def F (x : ℝ) := Real.log x - (x-1)/8

private theorem capacity : (2.9:ℝ)^2 / 7 < F 8 := by
  have h : (0.6925:ℝ) < Real.log 2 := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
    apply lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n:=7) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
  unfold F
  linarith

private theorem weight {t : ℝ} (ht : 0 ≤ t) (ht' : t < F 8) :
    ∃ x : ℝ, 1 ≤ x ∧ x < 8 ∧ F x = t := by
  have hf : ContinuousOn F (Set.Icc (1:ℝ) 8) :=
    (Real.continuousOn_log.mono (fun _ (hx : _ ∈ Set.Icc (1:ℝ) 8) => (zero_lt_one.trans_le hx.1).ne')).sub
      ((continuousOn_id.sub continuousOn_const).div_const _)
  have hlo : F 1 ≤ t := by simpa [F] using ht
  obtain ⟨x, ⟨hx, hx'⟩, he⟩ := intermediate_value_Icc (by norm_num) hf ⟨hlo, ht'.le⟩
  refine ⟨x, hx, lt_of_le_of_ne hx' ?_, he⟩
  intro h
  exact ht'.ne (he.symm.trans (congrArg F h))

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * 8 * (F x - F y) ≤ (x-y)*(8-y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' := (le_div_iff₀ hy).mp (show
    Real.log x - Real.log y + 1 ≤ x/y by linarith)
  unfold F
  linarith

/-- Schedule weights indexed by elapsed steps. The cap allows at most
one seventh of the full squared-drift budget in each call. -/
theorem schedule {m N : ℕ} {r : ℝ} (_hm : 39 ≤ m) (hN : 7*N ≤ m) (hr : 0 < r)
    (he : (m:ℝ)*r^2 = (2.9:ℝ)^2) :
    ∃ w : ℕ → ℝ, (∀ j ≤ N, 1 ≤ w j) ∧
      (∀ j < N, w (j+1) < 8 ∧ w (j+1)*8*r^2 ≤ (w j - w (j+1))*(8 - w (j+1))) := by
  have hw (j : ℕ) : ∃ x : ℝ, 1 ≤ x ∧ x < 8 ∧ F x = ((N-j:ℕ):ℝ)*r^2 := by
    apply weight (by positivity)
    have h : 7 * ((N-j:ℕ):ℝ) ≤ m := by exact_mod_cast (show 7*(N-j) ≤ m by omega)
    linarith only [capacity, he, mul_le_mul_of_nonneg_right h (sq_nonneg r)]
  choose w hw₁ hw₂ hw₃ using hw
  refine ⟨w, fun j _ => hw₁ j, fun j hj => ⟨hw₂ (j+1), ?_⟩⟩
  have ht := tangent (zero_lt_one.trans_le (hw₁ j)) (zero_lt_one.trans_le (hw₁ (j+1)))
  have heq : F (w j) - F (w (j+1)) = r^2 := by
    rw [hw₃, hw₃, Nat.cast_sub hj.le, Nat.cast_sub hj, Nat.cast_add_one]
    ring
  rwa [heq] at ht

end ThresholdHC.Revisits.Envelope
