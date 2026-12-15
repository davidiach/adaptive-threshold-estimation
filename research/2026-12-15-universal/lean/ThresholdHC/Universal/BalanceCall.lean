import ThresholdHC.Universal.CapFlow
import ThresholdHC.Universal.BalanceRegular
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid

/-!
# The observable outcomes of one capped balance walk

A natural stop on the last flip and survival through that flip are
different outcomes. The centered payment is adjusted only on survival.
The signed drift r is twice the signed gap.
-/
noncomputable section
namespace ThresholdHC.Universal.Moments
open Finset Likelihood CapFlow

def bal (n k : ℕ) : ℝ := 2*(k:ℝ)-n

def alive (r : ℝ) (n k : ℕ) : ℝ := mass n k * word r n k

/-- A natural stop on flip j+1, including k heads. -/
def stopped (r : ℝ) (j k : ℕ) : ℝ :=
  incoming j k * (1-keep (j+1) k) * word r (j+1) k

/-- Left outcomes are natural stops. Right outcomes survive all N draws. -/
abbrev Outcome (N : ℕ) := (Σ j : Fin N, Fin (j.val+2)) ⊕ Fin (N+1)

def p (N : ℕ) (r : ℝ) : Outcome N → ℝ
  | .inl ⟨j,k⟩ => stopped r j k
  | .inr k => alive r N k

def c (N : ℕ) : Outcome N → ℕ
  | .inl ⟨j,_⟩ => j.val+1
  | .inr _ => N

def z (N : ℕ) (a : ℝ) : Outcome N → ℝ
  | .inl ⟨j,k⟩ => bal (j.val+1) k/4
  | .inr k => (1+a)*bal N k/4

def cost (r : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range N, g r j
def age (r : ℝ) (N : ℕ) : ℝ := ∑ j ∈ range N, (j:ℝ) * g r j
def bonus (r a : ℝ) (N : ℕ) : ℝ := a*(2+a)*(N:ℝ)^2*(g r (N-1)-g r N)

theorem c_pos {N : ℕ} (hN : 0 < N) (o : Outcome N) : 0 < c N o := by
  rcases o with ⟨j,k⟩|k
  · exact Nat.succ_pos _
  · exact hN

theorem c_le (N : ℕ) (o : Outcome N) : c N o ≤ N := by
  rcases o with ⟨j,k⟩|k
  · exact j.isLt
  · exact le_rfl

theorem continuous_p (N : ℕ) (o : Outcome N) : Continuous (fun r : ℝ => p N r o) := by
  have hw (n k : ℕ) : Continuous fun r : ℝ => word r n k :=
    ((continuous_const.add continuous_id).pow _).mul
      ((continuous_const.sub continuous_id).pow _)
  rcases o with ⟨j,k⟩|k
  · exact continuous_const.mul (hw _ _)
  · exact continuous_const.mul (hw _ _)

theorem p_nonneg (N : ℕ) {r : ℝ} (hr : r^2 ≤ 1) (o : Outcome N) : 0 ≤ p N r o := by
  have hw (n k : ℕ) : 0 ≤ word r n k := by
    have hp : 0 ≤ 1+r := by nlinarith [sq_nonneg (1+r)]
    have hq : 0 ≤ 1-r := by nlinarith [sq_nonneg (1-r)]
    exact mul_nonneg (pow_nonneg hp _) (pow_nonneg hq _)
  rcases o with ⟨j,k⟩|k
  · refine mul_nonneg (mul_nonneg ?_ (sub_nonneg.mpr ?_)) (hw _ _)
    · unfold incoming
      refine div_nonneg (add_nonneg (mass_nonneg _ _) ?_) (by norm_num)
      split
      · exact le_rfl
      · exact mass_nonneg _ _
    · unfold keep
      push_cast
      rw [div_le_iff₀ (by positivity)]
      linarith [sq_nonneg (2*(k.val:ℝ)-(j.val+1))]
  · exact mul_nonneg (mass_nonneg _ _) (hw _ _)

/-- The finite outcome sum splits into natural and cap components. -/
theorem sum_outcome (N : ℕ) (r : ℝ) (A : ℕ → ℕ → ℝ) (D : ℕ → ℝ) (f : Outcome N → ℝ)
    (ha : ∀ j k, f (.inl ⟨j,k⟩) = A j k) (hd : ∀ k, f (.inr k) = D k) :
    ∑ o, p N r o * f o =
      (∑ j ∈ range N, ∑ k ∈ range (j+2), stopped r j k * A j k) +
      ∑ k ∈ range (N+1), alive r N k * D k := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [p, ha, hd]
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun k => stopped r j k * A j k) _

end ThresholdHC.Universal.Moments
