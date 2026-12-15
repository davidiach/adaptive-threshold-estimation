import ThresholdHC.Batches.Affinity
import ThresholdHC.Batches.Crossing

/-!
# From expected exposure on light labels to a two-point risk bound

Index rows by i and labels by k. The hard-label set H and cumulative
counts n can both depend on the row. The exposure bound concerns the
unconditional reference law, with no conditioning on past crossings.
-/

noncomputable section
namespace ThresholdHC.Batches
open Finset

variable {ι κ : Type*}

/-- Flips in batch j+1 of hard labels below the threshold at its start. -/
def lightExposure (H : Finset κ) (n : ℕ → κ → ℕ) (t : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ H, if (t j)^2 * n j k ≤ 1 then (n (j+1) k : ℝ) - n j k else 0

variable (s : Finset ι) (q : ι → ℝ) (H : ι → Finset κ) (n : ι → ℕ → κ → ℕ)
    (t : ℕ → ℝ) {R : ℕ} {B δ L : ℝ}
    (hB : 0 < B) (hd : 0 < δ) (hL : 0 ≤ L)
    (ht : ∀ j ≤ R, 0 < t j) (hend : t R = δ)
    (hmono : ∀ j < R, t (j+1) ≤ t j)
    (hscale : ∀ j < R, ((2:ℝ)^(R-1-j))^2 * (t (j+1))^2 ≤ 4*L*t j)
    (hq : ∀ i ∈ s, 0 ≤ q i) (h0 : ∀ i ∈ s, ∀ k ∈ H i, n i 0 k = 0)
    (hexp : ∀ j < R, (∑ i ∈ s, q i * lightExposure (H i) (n i) t j) ≤
      (4*B*δ/t j)*2^(R-1-j))

include hB hd hL ht hend hmono hscale hq h0 hexp

theorem capped_exposure :
    (∑ i ∈ s, q i * min 1 (δ^2 * (∑ k ∈ H i, n i R k : ℕ))) ≤ 32*B*δ*L := by
  let charge (i : ι) (j : ℕ) := lightExposure (H i) (n i) t j * (t (j+1))^2
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ range R, q i * charge i j := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hq i hi)
      rw [Nat.cast_sum]
      exact telescope (H i) (fun j k => (n i j k : ℝ)) t R
        (fun k hk => by simp [h0 i hi k hk]) (fun _ _ _ _ => Nat.cast_nonneg _)
        (fun j hj => ht (j+1) hj) hmono hend
    _ ≤ _ := by
      rw [sum_comm]
      apply expected_loss (t := t) hB hd hL (fun j hj => ht j hj.le) hscale
      intro j hj
      simp only [charge, ← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (hexp j hj) (sq_nonneg _)

variable (p r : ι → ℝ) (hd' : δ ≤ 1) (h1 : ∑ i ∈ s, q i = 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hp1 : ∑ i ∈ s, q i * p i = 1) (hr1 : ∑ i ∈ s, q i * r i = 1)
    (hprod : ∀ i ∈ s, p i * r i = (1-δ^2/4)^(∑ k ∈ H i, n i R k))
    (hbudget : 32*B*δ*L ≤ 1/8)

include hd' h1 hp hr hp1 hr1 hprod hbudget

/-- This average-risk inequality holds for each seed separately. -/
theorem batched_mse (z : ι → ℝ) {a b : ℝ} (hab : b ≤ a) :
    (7/8*(a-b)/2)^2 ≤
      ((∑ i ∈ s, q i * p i * (z i-a)^2) + (∑ i ∈ s, q i * r i * (z i-b)^2))/2 := by
  have hc := capped_exposure s q H n t hB hd hL ht hend hmono hscale hq h0 hexp
  exact affinity_mse s q p r (fun i => ∑ k ∈ H i, n i R k)
    hd hd' hq h1 hp hr hp1 hr1 hprod (hc.trans hbudget) z hab

end ThresholdHC.Batches
end
