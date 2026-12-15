import ThresholdHC.Tilt.FlowMass
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Conservation and survival probabilities of the tilted process

Sum the two incoming branches over head counts. The total is the
previous surviving mass. For the original balance walk this also
eliminates the second moment in the tilt.
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset

def original (p : ℝ) (j : ℕ) := ∑ k ∈ range (j+1), mass p j k

def survival (N p : ℝ) (j : ℕ) := ∑ k ∈ range (j+1), alive N p j k

private theorem append_total (p : ℝ) (n : ℕ) (row : ℕ → ℝ) :
    (∑ k ∈ range (n+2), append p n k row) = ∑ k ∈ range (n+1), row k := by
  unfold append
  rw [sum_add_distrib, sum_range_succ' _ (n+1), sum_range_succ _ (n+1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.not_succ_le_self,
    add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

private theorem balance_sq (p : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    mass p (n+1) k * balance (n+1) k ^ 2 =
      ((n:ℝ)+1)^2 * (append p n k (mass p n) - mass p (n+1) k) := by
  unfold append
  rw [add_head p n k, add_tail p n k hk, balance, Nat.cast_succ]
  field_simp
  ring

/-- The probability of surviving through draw j, including the case j=N. -/
theorem survival_eq (N p : ℝ) (j : ℕ) (hj : 0 < j) (hN : (j:ℝ) ≤ N) :
    survival N p j = original p j +
      (j * original p j + (j:ℝ)^2 * (original p (j-1) - original p j))/(4*N) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  unfold survival original
  rw [Nat.succ_sub_one, ← append_total p n (mass p n), ← sum_sub_distrib, mul_sum,
    mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [alive_eq N p (n+1) k hN h, H, Nat.cast_succ, ← balance_sq p n k h]
  ring

/-- Natural stops through time n together with survivors at n
have total probability one. At the cap the latter exit forcibly. -/
theorem law_total (N p : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ k ∈ range (j+1), stopped N p j k) + survival N p n = 1 := by
  induction n with
  | zero => simp [stopped, survival, alive]
  | succ n ih =>
    rw [sum_range_succ, add_assoc]
    refine Eq.trans ?_ ih
    apply congrArg (_ + ·)
    unfold survival
    rw [← sum_add_distrib, ← append_total p n (alive N p n)]
    refine sum_congr rfl fun k _ => ?_
    rw [alive, stopped]
    ring

theorem law_nonneg {N p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n k : ℕ}
    (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    0 ≤ alive N p n k ∧ 0 ≤ stopped N p n k := by
  by_cases h : n = 0
  · subst n
    simp [alive, stopped, show k = 0 by omega]
  have hpos := Nat.pos_of_ne_zero h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hpos
  have hw : 0 ≤ mass p n k := by
    have := hp.1
    have := sub_nonneg.mpr hp.2
    unfold mass
    positivity
  rw [alive_eq N p n k hn hk, stopped_eq N p n k hpos hn hk]
  exact ⟨mul_nonneg hw (H_pos hn' hn _).le,
    mul_nonneg (mul_nonneg hw (by positivity)) (B_pos hn' hn _).le⟩

end ThresholdHC.Tilt
end
