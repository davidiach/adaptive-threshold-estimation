import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# One-flip marginals of repeated balance walks

A mixture component fixes a history up to a call's start and a cap longer
than the current age. Its weight is the probability of the history before
the survival test. The sum over heads includes the fair survival mass.
-/
noncomputable section
namespace ThresholdHC.Universal.Likelihood
open Finset

abbrev Test := ℝ → ℝ → ℝ
abbrev Law := Test → ℝ

def mass (n k : ℕ) : ℝ := (n.choose k : ℝ)^2 / 4^n

def word (r : ℝ) (n k : ℕ) : ℝ := (1+r)^k * (1-r)^(n-k)

def mix (x : ℝ) : ℝ := (9+x)/10

def now (r P Q : ℝ) (n : ℕ) (f : Test) : ℝ :=
  ∑ k ∈ range (n+1), mass n k *
    f (P * mix (word r n k)) (Q * mix (word (-r) n k))

def later (r P Q : ℝ) (n : ℕ) (f : Test) : ℝ :=
  ∑ k ∈ range (n+1), mass n k *
    ((f (P * mix (word r n k * (1+r))) (Q * mix (word (-r) n k * (1-r))) +
      f (P * mix (word r n k * (1-r))) (Q * mix (word (-r) n k * (1+r)))) / 2)

/-- The pre-flip and post-flip laws are mixtures over the same call histories. -/
def BalanceStep (r : ℝ) (μ ν : Law) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (w P Q : ι → ℝ) (n : ι → ℕ),
    (∀ i ∈ s, 0 ≤ w i ∧ 0 ≤ P i ∧ 0 ≤ Q i) ∧
    (∀ f, μ f = ∑ i ∈ s, w i * now r (P i) (Q i) (n i) f) ∧
    (∀ f, ν f = ∑ i ∈ s, w i * later r (P i) (Q i) (n i) f)

end ThresholdHC.Universal.Likelihood
