import ThresholdHC.Revisits.AffinityRisk
import ThresholdHC.Revisits.AffinityBayes
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sampling interpretation of the four-atom likelihoods

Draw each label's type independently once. Its conditional drift stays
fixed whenever that label is revisited. For either experiment and every
test of the report, summing over these latent types gives the same
expectation as the count recursion.
-/

noncomputable section
namespace ThresholdHC.Revisits.Affinity
open Finset Envelope

def atomP (j : Fin 4) : ℝ :=
  (if j.val = 0 then 39582 else if j.val = 1 then 400 else if j.val = 2 then 15 else 3)/40000

def atomX (plus : Bool) (j : Fin 4) : ℝ :=
  let x : ℝ := if j.val = 0 then 0.000000001 else if j.val = 1 then 0.178
    else if j.val = 2 then -0.368 else 0.460
  if plus then x else -x

theorem atomP_pos (j : Fin 4) : 0 < atomP j := by
  unfold atomP
  split_ifs <;> norm_num

theorem atomX_bounds (plus : Bool) (j : Fin 4) :
    0 < |atomX plus j| ∧ |atomX plus j| ≤ 1 := by
  unfold atomX
  split_ifs <;> norm_num

private theorem four (g : Fin 4 → ℝ) :
    ∑ j, g j = g 0 + g 1 + g 2 + g 3 := by
  simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
  change g 0 + (g 1 + (g 2 + g 3)) = _
  ring

theorem atomP_total : ∑ j, atomP j = 1 := by
  rw [four]
  norm_num [atomP]

def target (plus : Bool) : ℝ := ∑ j, if 0 < atomX plus j then atomP j else 0

theorem target_eq (plus : Bool) :
    target plus = if plus then 39985/40000 else 15/40000 := by
  cases plus <;> norm_num [target, four, atomP, atomX]

theorem contrast_eq : target true - target false = contrast := by
  norm_num [target_eq, contrast]

theorem same_gaps (j : Fin 4) : |atomX true j| / 2 = |atomX false j| / 2 := by
  simp [atomX]

theorem modulus_eq (B : ℝ) (plus : Bool) :
    modulus B = ∑ j, atomP j * min 1 (1 / ((|atomX plus j| / 2) * Real.sqrt B)) := by
  rw [four]
  cases plus <;> norm_num [atomP, atomX, modulus] <;> ring

def prior4 (h : Fin 256 → Fin 4) := ∏ j, atomP (h j)

theorem prior4_nonneg (h : Fin 256 → Fin 4) : 0 ≤ prior4 h :=
  prod_nonneg fun j _ => (atomP_pos (h j)).le

theorem prior4_total : ∑ h, prior4 h = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin 256 => Fin 4) (fun _ j => atomP j)
  simp only [atomP_total, prod_const_one] at he
  exact he.symm

private def term (plus : Bool) (a b : ℕ) (j : Fin 4) :=
  atomP j * (1+atomX plus j)^a * (1-atomX plus j)^b

private theorem sum_term (plus : Bool) (a b : ℕ) :
    (∑ j, term plus a b j) = if plus then factor (a+b) a else factor (b+a) b := by
  rw [four]
  cases plus <;> norm_num [factor, likelihood, term, atomP, atomX] <;> ring

private def weight (plus : Bool) (a b : Counts) (h : Fin 256 → Fin 4) :=
  ∏ i, term plus (a i) (b i) (h i)

private theorem sum_weight (plus : Bool) (a b : Counts) :
    (∑ h, weight plus a b h) = if plus then prob a b else prob b a := by
  have he := Fintype.prod_sum (κ := fun _ : Fin 256 => Fin 4)
    (fun i j => term plus (a i) (b i) j)
  unfold weight
  rw [← he]
  cases plus <;> simp only [sum_term, prob, Bool.false_eq_true, ↓reduceIte]

private theorem change_factor (f g : Fin 256 → ℝ) (i : Fin 256) (r : ℝ)
    (hi : f i = g i * r) (hj : ∀ j, j ≠ i → f j = g j) :
    (∏ j, f j) = (∏ j, g j) * r := by
  have he : (∏ j ∈ univ.erase i, f j) = ∏ j ∈ univ.erase i, g j :=
    prod_congr rfl fun j h => hj j (mem_erase.mp h).1
  rw [← prod_erase_mul univ f (mem_univ i), ← prod_erase_mul univ g (mem_univ i), he, hi,
    mul_assoc]

private theorem head_weight (plus : Bool) (a b : Counts) (h : Fin 256 → Fin 4) (i : Fin 256) :
    weight plus (bump a i) b h = weight plus a b h * (1+atomX plus (h i)) := by
  refine change_factor _ _ i _ ?_ ?_
  · simp only [term, bump, Function.update_self, pow_succ]
    ring
  · intro j hj
    rw [bump, Function.update_of_ne hj]

private theorem tail_weight (plus : Bool) (a b : Counts) (h : Fin 256 → Fin 4) (i : Fin 256) :
    weight plus a (bump b i) h = weight plus a b h * (1-atomX plus (h i)) := by
  refine change_factor _ _ i _ ?_ ?_
  · simp only [term, bump, Function.update_self, pow_succ]
    ring
  · intro j hj
    rw [bump, Function.update_of_ne hj]

private theorem expect_weight (p : Plan 256) (plus : Bool) (f : ℝ → ℝ) (a b : Counts) :
    expect plus f p a b =
      ∑ h, weight plus a b h * p.conditional (fun j => atomX plus (h j)) f := by
  induction p generalizing a b with
  | report z => rw [expect, ← sum_weight, sum_mul]; rfl
  | flip i p q ih₁ ih₂ =>
    rw [expect, ih₁, ih₂, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [head_weight, tail_weight, Plan.conditional]
    ring

/-- Assigning hidden types independently and then observing conditionally
biased flips gives exactly the likelihood-weighted leaf expectation. -/
theorem expect_mixture (p : Plan 256) (plus : Bool) (f : ℝ → ℝ) :
    expect plus f p (fun _ => 0) (fun _ => 0) =
      ∑ h, prior4 h * p.conditional (fun j => atomX plus (h j)) f := by
  simpa only [weight, term, pow_zero, mul_one, prior4] using
    expect_weight p plus f (fun _ => 0) (fun _ => 0)

/-- The risk uses the probability of positive drift under the specified law. -/
theorem mse_mixture (p : Plan 256) (plus : Bool) :
    mse p plus = ∑ h, prior4 h * p.conditional (fun j => atomX plus (h j))
      (fun z => (z - target plus)^2) := by
  rw [mse, expect_mixture, target_eq]

theorem expect_total (p : Plan 256) (plus : Bool) :
    expect plus (fun _ => 1) p (fun _ => 0) (fun _ => 0) = 1 := by
  simp only [expect_mixture, Plan.conditional_one, mul_one, prior4_total]

theorem expect_positive (p : Plan 256) (plus : Bool) {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ expect plus f p (fun _ => 0) (fun _ => 0) := by
  rw [expect_mixture]
  exact sum_nonneg fun h _ => mul_nonneg (prior4_nonneg h)
    (p.conditional_nonneg (fun j => (atomX_bounds plus (h j)).2) hf)

end ThresholdHC.Revisits.Affinity
end
