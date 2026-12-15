import ThresholdHC.Revisits.CapPotential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Single-label updates of likelihood products

All identities are conditional on any observed history and on the
chosen next label. The two continuations are equally likely under the
fair reference law.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open Finset

variable {m : ℕ}

def mass (x : Fin m → ℝ) := ∏ j, mix (x j)

def phi (w : ℕ → ℝ) (a : Fin m → ℕ) (x : Fin m → ℝ) := ∏ j, pot (w (a j)) (x j)

def up (x : Fin m → ℝ) (i : Fin m) (r : ℝ) := Function.update x i (x i * (1+r))

def bump (a : Fin m → ℕ) (i : Fin m) := Function.update a i (a i + 1)

@[simp] theorem mass_init : mass (fun _ : Fin m => (1 : ℝ)) = 1 := by
  simp [mass, show mix 1 = 1 by unfold mix; ring]

@[simp] theorem phi_init (w : ℕ → ℝ) (a : Fin m → ℕ) : phi w a (fun _ => 1) = 1 := by
  simp [phi, pot_one]

theorem mass_pos {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) : 0 < mass x :=
  prod_pos fun j _ => mix_pos (hx j)

theorem mass_sq_le_phi {N : ℕ} {w : ℕ → ℝ} {a : Fin m → ℕ}
    (hw : ∀ j ≤ N, 1 ≤ w j) (ha : ∀ j, a j ≤ N) (x : Fin m → ℝ) :
    mass x ^ 2 ≤ phi w a x := by
  rw [mass, ← prod_pow]
  exact prod_le_prod₀ (fun j _ => sq_nonneg _) (fun j _ => pot_ge (hw _ (ha j)))

private theorem mass_at (x : Fin m → ℝ) (i : Fin m) :
    mass x = mix (x i) * ∏ j ∈ univ.erase i, mix (x j) :=
  (mul_prod_erase univ (fun j => mix (x j)) (mem_univ i)).symm

private theorem mass_up (x : Fin m → ℝ) (i : Fin m) (r : ℝ) :
    mass (up x i r) = mix (x i * (1+r)) * ∏ j ∈ univ.erase i, mix (x j) := by
  rw [mass_at _ i, up, Function.update_self]
  apply congrArg (mix (x i * (1+r)) * ·)
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem phi_at (w : ℕ → ℝ) (a : Fin m → ℕ) (x : Fin m → ℝ) (i : Fin m) :
    phi w a x = pot (w (a i)) (x i) * ∏ j ∈ univ.erase i, pot (w (a j)) (x j) :=
  (mul_prod_erase univ (fun j => pot (w (a j)) (x j)) (mem_univ i)).symm

private theorem phi_up (w : ℕ → ℝ) (a : Fin m → ℕ) (x : Fin m → ℝ) (i : Fin m) (r : ℝ) :
    phi w (bump a i) (up x i r) =
      pot (w (a i + 1)) (x i * (1+r)) * ∏ j ∈ univ.erase i, pot (w (a j)) (x j) := by
  rw [phi_at _ _ _ i, up, bump, Function.update_self, Function.update_self]
  apply congrArg (pot (w (a i + 1)) (x i * (1+r)) * ·)
  refine prod_congr rfl fun j hj => ?_
  simp only [Function.update_of_ne (mem_erase.mp hj).1]

/-- The fair average preserves each one-sided likelihood. -/
theorem mass_step (x : Fin m → ℝ) (i : Fin m) (r : ℝ) :
    (mass (up x i r) + mass (up x i (-r)))/2 = mass x := by
  rw [mass_up, mass_up, mass_at x i]
  unfold mix
  ring

/-- The fair average of the quadratic potential grows at most by the
one-label factor, regardless of which eligible label is selected. -/
theorem phi_step {N : ℕ} {w : ℕ → ℝ} {a : Fin m → ℕ} {x : Fin m → ℝ} {r : ℝ}
    (hw : ∀ j ≤ N, 1 ≤ w j)
    (hs : ∀ j < N, w (j+1) < 8 ∧ w (j+1)*8*r^2 ≤ (w j - w (j+1))*(8 - w (j+1)))
    (ha : ∀ j, a j ≤ N) (hx : ∀ j, 0 ≤ x j) (i : Fin m) (hi : a i < N) :
    (phi w (bump a i) (up x i r) + phi w (bump a i) (up x i (-r)))/2 ≤
      (1+8*r^2/125^2)*phi w a x := by
  have hh : 0 ≤ ∏ j ∈ univ.erase i, pot (w (a j)) (x j) :=
    prod_nonneg fun j _ => (sq_nonneg _).trans (pot_ge (hw _ (ha j)))
  obtain ⟨hu,hd⟩ := hs _ hi
  have hv := pot_step (hw _ hi) hu hd (hx i)
  rw [phi_up, phi_up, phi_at w a x i, ← sub_eq_add_neg]
  convert mul_le_mul_of_nonneg_right hv hh using 1 <;> ring

/-- Opposite likelihoods retain a lower bound for their mixed product. -/
theorem mass_cross {x y : Fin m → ℝ} {r : ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ j, x j * y j ≤ 1) (i : Fin m) :
    (1-r^2/125^2)*mass x*mass y ≤
      (mass (up x i r)*mass (up y i (-r)) + mass (up x i (-r))*mass (up y i r))/2 := by
  have hh : 0 ≤ (∏ j ∈ univ.erase i, mix (x j)) * ∏ j ∈ univ.erase i, mix (y j) :=
    mul_nonneg (prod_nonneg fun j _ => (mix_pos (hx j)).le)
      (prod_nonneg fun j _ => (mix_pos (hy j)).le)
  have hc := cross_step (r := r) (hx i) (hy i) (hxy i)
  simp only [mass_up, mass_at x i, mass_at y i, ← sub_eq_add_neg]
  convert mul_le_mul_of_nonneg_right hc hh using 1 <;> ring

end ThresholdHC.Revisits.Envelope
