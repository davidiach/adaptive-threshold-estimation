import ThresholdHC.Revisits.HardBudget

/-!
# Truncating a decision tree at a per-label limit

The first query that would exceed the limit is replaced by a midpoint
report. For every fixed assignment of drifts, the increase in squared
risk is at most one quarter of the probability of reaching such a query.
-/

noncomputable section
namespace ThresholdHC.Deep
open ThresholdHC.Revisits.Envelope

variable {m : ℕ}

/-- Stop just before requesting flip N+1 of any label. -/
def cut : Plan m → ℕ → (Fin m → ℕ) → Plan m
  | .report z, _, _ => .report z
  | .flip i p q, N, a =>
    if N ≤ a i then .report (1/2)
    else .flip i (cut p N (bump a i)) (cut q N (bump a i))

/-- Conditional probability that a query exceeds the per-label limit.
An ordinary leaf, including a voluntary midpoint report, is not a hit. -/
def hit : Plan m → ℕ → (Fin m → ℕ) → (Fin m → ℝ) → ℝ
  | .report _, _, _, _ => 0
  | .flip i p q, N, a, d =>
    if N ≤ a i then 1
    else (1+d i)/2 * hit p N (bump a i) d + (1-d i)/2 * hit q N (bump a i) d

theorem cut_atMost (p : Plan m) (N : ℕ) (a : Fin m → ℕ) {t : ℕ}
    (h : p.atMost m a t) : (cut p N a).atMost N a t := by
  induction p generalizing a t with
  | report z => trivial
  | flip i p q ih₁ ih₂ =>
    rw [cut]
    split
    · trivial
    next hi =>
      obtain ⟨ht,_,hp,hq⟩ := h
      exact ⟨ht, Nat.lt_of_not_ge hi, ih₁ _ hp, ih₂ _ hq⟩

theorem hit_mem (p : Plan m) (N : ℕ) (a : Fin m → ℕ) (d : Fin m → ℝ)
    (hd : ∀ i, |d i| ≤ 1) : hit p N a d ∈ Set.Icc (0:ℝ) 1 := by
  induction p generalizing a with
  | report z => exact ⟨le_rfl, zero_le_one⟩
  | flip i p q ih₁ ih₂ =>
    rw [hit]
    split
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨hl,hu⟩ := abs_le.mp (hd i)
    have h₁ : 0 ≤ (1+d i)/2 := by linarith
    have h₂ : 0 ≤ (1-d i)/2 := by linarith
    obtain ⟨hp,hp'⟩ := ih₁ (bump a i)
    obtain ⟨hq,hq'⟩ := ih₂ (bump a i)
    refine ⟨add_nonneg (mul_nonneg h₁ hp) (mul_nonneg h₂ hq), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left hp' h₁)
      (mul_le_mul_of_nonneg_left hq' h₂)).trans_eq (by ring)

theorem cut_loss (p : Plan m) (N : ℕ) (a : Fin m → ℕ) (d : Fin m → ℝ)
    (hd : ∀ i, |d i| ≤ 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (cut p N a).conditional d (fun z => (z-θ)^2) ≤
      p.conditional d (fun z => (z-θ)^2) + hit p N a d / 4 := by
  induction p generalizing a with
  | report z => simp [cut, hit]
  | flip i p q ih₁ ih₂ =>
    by_cases h : N ≤ a i
    · have h0 := (Plan.flip i p q).conditional_nonneg hd
        (f := fun z => (z-θ)^2) (fun _ => sq_nonneg _)
      rw [cut, hit, ite_eq_left h, ite_eq_left h, Plan.conditional]
      linarith only [h0, mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)]
    obtain ⟨hl,hu⟩ := abs_le.mp (hd i)
    have hp := mul_le_mul_of_nonneg_left (ih₁ (bump a i))
      (show 0 ≤ (1+d i)/2 by linarith)
    have hq := mul_le_mul_of_nonneg_left (ih₂ (bump a i))
      (show 0 ≤ (1-d i)/2 by linarith)
    rw [cut, hit, ite_eq_right h, ite_eq_right h, Plan.conditional, Plan.conditional]
    linarith only [hp, hq]

end ThresholdHC.Deep
end
