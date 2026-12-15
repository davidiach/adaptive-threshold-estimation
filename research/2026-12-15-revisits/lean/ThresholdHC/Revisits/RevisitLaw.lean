import ThresholdHC.Revisits.RevisitRisk

/-!
# Sampling interpretation of the shifted law

A latent Boolean is drawn once for each label, independently. Conditional
on all these choices, a flip of label i has probability (1 + d i)/2 of
taking its first branch. The likelihood recursion at the leaves gives
the same expectation for every test of the reported value.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open Finset
variable {m : ℕ}

/-- Expectation under the shifted likelihood relative to the fair tree. -/
def Plan.expect (r η : ℝ) (f : ℝ → ℝ) : Plan m → (Fin m → ℝ) → (Fin m → ℝ) → ℝ
  | .report z, x, u => shifted x u * f z
  | .flip i p q, x, u =>
      (p.expect r η f (up x i r) (up u i η) + q.expect r η f (up x i (-r)) (up u i (-η)))/2

private theorem Plan.risk_eq_expect (p : Plan m) (r η θ : ℝ) (x u : Fin m → ℝ) :
    p.risk r η θ x u = p.expect r η (fun z => (z-θ)^2) x u := by
  induction p generalizing x u with
  | report z => rfl
  | flip i p q ih₁ ih₂ => simp only [risk, expect, ih₁, ih₂]

theorem Plan.mse_eq_expect (p : Plan m) (r η θ : ℝ) :
    p.mse r η θ = p.expect r η (fun z => (z-θ)^2) (fun _ => 1) (fun _ => 1) :=
  p.risk_eq_expect r η θ _ _

/-- Conditional expectation with fixed drifts. Returning to a label
uses the same drift, even after any number of intervening flips. -/
def Plan.conditional (d : Fin m → ℝ) (f : ℝ → ℝ) : Plan m → ℝ
  | .report z => f z
  | .flip i p q => (1+d i)/2 * p.conditional d f + (1-d i)/2 * q.conditional d f

/-- A strong label has probability 1/125. -/
def prior (b : Fin m → Bool) : ℝ := ∏ j, if b j then (1:ℝ)/125 else 124/125

def drift (b : Fin m → Bool) (r η : ℝ) (i : Fin m) := if b i then r else η

private def weight (b : Fin m → Bool) (x u : Fin m → ℝ) :=
  ∏ j, if b j then x j/125 else 124*u j/125

private theorem sum_weight (x u : Fin m → ℝ) :
    (∑ b : Fin m → Bool, weight b x u) = shifted x u := by
  have he := Fintype.prod_sum (κ := fun _ : Fin m => Bool)
    (fun j b => if b then x j/125 else 124*u j/125)
  unfold weight shifted
  rw [← he]
  refine prod_congr rfl fun j _ => ?_
  simp
  ring

private theorem weight_up (b : Fin m → Bool) (x u : Fin m → ℝ) (i : Fin m) (r η : ℝ) :
    weight b (up x i r) (up u i η) = weight b x u * (1+drift b r η i) := by
  let L := fun j => if b j then x j/125 else 124*u j/125
  have he : weight b (up x i r) (up u i η) =
      ∏ j, (L j * (if j = i then 1+drift b r η i else 1)) := by
    refine prod_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      cases hb : b i <;> simp [up, L, drift, hb] <;> ring
    · simp [up, h, L]
  rw [he, prod_mul_distrib]
  simp [weight, L]

private theorem Plan.expect_weight (p : Plan m) (r η : ℝ) (f : ℝ → ℝ) (x u : Fin m → ℝ) :
    p.expect r η f x u =
      ∑ b : Fin m → Bool, weight b x u * p.conditional (drift b r η) f := by
  induction p generalizing x u with
  | report z => rw [expect, ← sum_weight, sum_mul]; rfl
  | flip i p q ih₁ ih₂ =>
    rw [expect, ih₁, ih₂, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    have he : drift b (-r) (-η) i = -drift b r η i := by unfold drift; split <;> rfl
    rw [weight_up, weight_up, he, conditional]
    ring

/-- Equivalence with independent latent types and conditionally biased flips. -/
theorem Plan.expect_mixture (p : Plan m) (r η : ℝ) (f : ℝ → ℝ) :
    p.expect r η f (fun _ => 1) (fun _ => 1) =
      ∑ b : Fin m → Bool, prior b * p.conditional (drift b r η) f := by
  simpa only [weight, mul_one, prior] using p.expect_weight r η f (fun _ => 1) (fun _ => 1)

/-- Actual MSE under the two-type experiment, for either sign of both drifts. -/
theorem Plan.mse_mixture (p : Plan m) (r η θ : ℝ) :
    p.mse r η θ =
      ∑ b : Fin m → Bool, prior b * p.conditional (drift b r η) (fun z => (z-θ)^2) := by
  rw [mse_eq_expect, expect_mixture]

theorem prior_total (m : ℕ) : ∑ b : Fin m → Bool, prior b = 1 := by
  have h := sum_weight (fun _ : Fin m => 1) (fun _ => 1)
  norm_num [weight, prior, shifted] at h ⊢
  exact h

theorem prior_nonneg (b : Fin m → Bool) : 0 ≤ prior b :=
  prod_nonneg fun _ _ => by split <;> norm_num

theorem Plan.conditional_one (p : Plan m) (d : Fin m → ℝ) :
    p.conditional d (fun _ => 1) = 1 := by
  induction p with
  | report z => rfl
  | flip i p q ih₁ ih₂ => rw [conditional, ih₁, ih₂]; ring

theorem Plan.expect_one (p : Plan m) (r η : ℝ) :
    p.expect r η (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1 := by
  simp only [expect_mixture, conditional_one, mul_one, prior_total]

theorem Plan.conditional_nonneg (p : Plan m) {d : Fin m → ℝ} (hd : ∀ i, |d i| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ p.conditional d f := by
  induction p with
  | report z => exact hf z
  | flip i p q ih₁ ih₂ =>
    obtain ⟨hl,hu⟩ := abs_le.mp (hd i)
    rw [conditional]
    exact add_nonneg (mul_nonneg (by linarith) ih₁) (mul_nonneg (by linarith) ih₂)

theorem Plan.expect_nonneg (p : Plan m) {r η : ℝ} (hr : |r| ≤ 1) (he : |η| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ p.expect r η f (fun _ => 1) (fun _ => 1) := by
  rw [expect_mixture]
  refine sum_nonneg fun b _ => mul_nonneg (prior_nonneg b) (p.conditional_nonneg ?_ hf)
  intro j
  unfold drift
  split
  · exact hr
  · exact he

theorem Plan.expect_linear (p : Plan m) (r η c : ℝ) (f g : ℝ → ℝ) (x u : Fin m → ℝ) :
    p.expect r η (fun z => c * f z + g z) x u =
      c * p.expect r η f x u + p.expect r η g x u := by
  induction p generalizing x u with
  | report z => simp only [expect]; ring
  | flip i p q ih₁ ih₂ => simp only [expect, ih₁, ih₂]; ring

end ThresholdHC.Revisits.Envelope
end
