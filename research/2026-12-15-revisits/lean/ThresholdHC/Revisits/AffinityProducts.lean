import ThresholdHC.Revisits.AffinityReal
import ThresholdHC.Revisits.RevisitState

/-!
# Products of the single-coin likelihoods and affinity bounds

At each step the sampler changes just one pair of counts. The remaining
factors in each product are common to both branches, even if the selected
coin has already been used.
-/

noncomputable section
namespace ThresholdHC.Revisits.Affinity
open Finset Envelope

/-- Fair-reference likelihood for the positive experiment. Swapping the
two count vectors gives the likelihood for the reflected experiment. -/
def prob (a b : Fin 256 → ℕ) := ∏ i, factor (a i + b i) (a i)

def potential (a b : Fin 256 → ℕ) := ∏ i, lower (a i + b i) (a i)

theorem prob_zero : prob (fun _ => 0) (fun _ => 0) = 1 := by
  simp [prob, factor_zero]

theorem potential_zero : potential (fun _ => 0) (fun _ => 0) = 1 := by
  simp [potential, lower_zero]

theorem prob_nonneg (a b : Fin 256 → ℕ) : 0 ≤ prob a b :=
  prod_nonneg fun _ _ => factor_nonneg _ _

theorem potential_nonneg (a b : Fin 256 → ℕ) : 0 ≤ potential a b :=
  prod_nonneg fun _ _ => lower_nonneg _ _

theorem potential_le (a b : Fin 256 → ℕ) (h : ∀ i, a i + b i ≤ 100) :
    potential a b ^ 2 ≤ prob a b * prob b a := by
  unfold potential prob
  rw [← prod_pow, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
  have hi := lower_le (a i + b i) (a i) (h i) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at hi
  rw [Nat.add_comm (b i)]
  exact hi

private theorem product_at (f : ℕ → ℕ → ℝ) (a b : Fin 256 → ℕ) (i : Fin 256) :
    (∏ j, f (a j + b j) (a j)) =
      f (a i + b i) (a i) * ∏ j ∈ univ.erase i, f (a j + b j) (a j) :=
  (mul_prod_erase univ (fun j => f (a j + b j) (a j)) (mem_univ i)).symm

private theorem product_step (f : ℕ → ℕ → ℝ) (a b : Fin 256 → ℕ) (i : Fin 256) :
    ((∏ j, f (bump a i j + b j) (bump a i j)) +
      (∏ j, f (a j + bump b i j) (a j)))/2 =
    ((f (a i + b i + 1) (a i) + f (a i + b i + 1) (a i + 1))/2) *
      ∏ j ∈ univ.erase i, f (a j + b j) (a j) := by
  have ha : (∏ j ∈ univ.erase i, f (bump a i j + b j) (bump a i j)) =
      ∏ j ∈ univ.erase i, f (a j + b j) (a j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [bump, Function.update_of_ne (mem_erase.mp hj).1]
  have hb : (∏ j ∈ univ.erase i, f (a j + bump b i j) (a j)) =
      ∏ j ∈ univ.erase i, f (a j + b j) (a j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [bump, Function.update_of_ne (mem_erase.mp hj).1]
  rw [product_at f (bump a i) b i, product_at f a (bump b i) i, ha, hb]
  simp only [bump, Function.update_self, Nat.add_right_comm (a i) 1, ← Nat.add_assoc]
  ring

theorem prob_step (a b : Fin 256 → ℕ) (i : Fin 256) :
    (prob (bump a i) b + prob a (bump b i))/2 = prob a b := by
  unfold prob
  rw [product_step, factor_step _ _ (Nat.le_add_right _ _), product_at factor a b i]

theorem potential_step (a b : Fin 256 → ℕ) (i : Fin 256) (hi : a i + b i < 100) :
    0.999994396 * potential a b ≤
      (potential (bump a i) b + potential a (bump b i))/2 := by
  unfold potential
  rw [product_step, product_at lower a b i, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lower_step _ _ hi (Nat.le_add_right _ _))
    (prod_nonneg fun _ _ => lower_nonneg _ _)

end ThresholdHC.Revisits.Affinity
end
