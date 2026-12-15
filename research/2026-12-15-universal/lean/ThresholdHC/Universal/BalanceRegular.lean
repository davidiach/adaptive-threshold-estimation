import ThresholdHC.Universal.BinomialSquare
import ThresholdHC.Universal.LikelihoodDefs

/-!
# Uncapped balance survival

We derive the three-term recurrence and ratio bounds directly from the
binomial-square mass. The successive survival ratios increase and stay
between one half and the corresponding fair-walk ratios.
-/

noncomputable section
namespace ThresholdHC.Universal
open Finset Likelihood

/-- Survival at depth n for signed drift r. -/
def g (r : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), mass n k * word r n k

private theorem w_eq (r : ℝ) (n k : ℕ) :
    mass n k * word r n k = BinomialSquare.w ((1+r)/4) ((1-r)/4) n k := by
  unfold mass word BinomialSquare.w
  by_cases hk : k ≤ n
  · rw [div_pow, div_pow, mul_assoc ((n.choose k:ℝ)^2), div_mul_div_comm,
      ← pow_add, Nat.add_sub_of_le hk]
    ring
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

private theorem g_eq (r : ℝ) (n : ℕ) :
    g r n = BinomialSquare.S ((1+r)/4) ((1-r)/4) n := by
  exact sum_congr rfl fun k _ => w_eq r n k

theorem g_up (r : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ range (n+2), mass (n+1) k * word r (n+1) k * (k:ℝ)^2 * f k =
      ((n:ℝ)+1)^2 * ((1+r)/4) * ∑ k ∈ range (n+1), mass n k * word r n k * f (k+1:ℝ) := by
  simp only [w_eq]
  exact BinomialSquare.up _ _ n f

theorem g_down (r : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ range (n+2), mass (n+1) k * word r (n+1) k * ((n:ℝ)+1-k)^2 * f k =
      ((n:ℝ)+1)^2 * ((1-r)/4) * ∑ k ∈ range (n+1), mass n k * word r n k * f k := by
  simp only [w_eq]
  exact BinomialSquare.down _ _ n f

theorem g_center (r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+2), mass (n+1) k * word r (n+1) k * (2*k-((n+1:ℕ):ℝ):ℝ) =
      ((n:ℝ)+1) * (r/2) * g r n := by
  simp only [w_eq, g_eq]
  rw [show r/2=(1+r)/4-(1-r)/4 by ring]
  exact BinomialSquare.balance_eq _ _ n

theorem g_two_step (r : ℝ) (n : ℕ) :
    ((n:ℝ)+2) * g r (n+2) =
      (n+3/2:ℝ) * g r (n+1) - (n+1:ℝ) * (r^2/4) * g r n := by
  simp only [g_eq]
  linear_combination BinomialSquare.two_step ((1+r)/4) ((1-r)/4) n

theorem g_zero (r : ℝ) : g r 0 = 1 := by simp [g,mass,word]

theorem g_one (r : ℝ) : g r 1 = 1/2 := by
  rw [g, sum_range_succ, sum_range_succ]
  simp [mass, word]
  ring

theorem g_next (r : ℝ) (n : ℕ) :
    ((n:ℝ)+1)*g r (n+1) = ((n:ℝ)+1/2)*g r n -
      (r/2)*(∑ k ∈ range (n+1), (mass n k*word r n k)*(2*(k:ℝ)-n)) := by
  simp only [g_eq, w_eq]
  have h := BinomialSquare.next ((1+r)/4) ((1-r)/4) n
  unfold BinomialSquare.balance at h
  linear_combination h
