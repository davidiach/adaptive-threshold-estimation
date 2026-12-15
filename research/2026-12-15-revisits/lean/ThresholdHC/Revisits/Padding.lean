import ThresholdHC.Revisits.RevisitLaw

/-!
# Padding an early report with fresh labels

If fewer than m flips have been made, some label in Fin m has never
been used. A padding query on such a label uses either outcome to
continue with the very same report. This preserves the distribution
of that report for every fixed assignment of drift values.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open Finset
variable {m : ℕ}

/-- The same limits as legal, with early reports permitted. -/
def Plan.atMost (N : ℕ) : Plan m → (Fin m → ℕ) → ℕ → Prop
  | .report _, _, _ => True
  | .flip i p q, a, t => 0 < t ∧ a i < N ∧
      p.atMost N (bump a i) (t-1) ∧ q.atMost N (bump a i) (t-1)

private def finish (z : ℝ) : ℕ → (Fin m → ℕ) → Plan m
  | 0, _ => .report z
  | t+1, a =>
    if h : ∃ i, a i = 0 then
      let i := h.choose
      let next := finish z t (bump a i)
      .flip i next next
    else .report z

private def Plan.padFrom : Plan m → (Fin m → ℕ) → ℕ → Plan m
  | .report z, a, t => finish z t a
  | .flip i p q, a, t =>
    .flip i (p.padFrom (bump a i) (t-1)) (q.padFrom (bump a i) (t-1))

/-- Preserve all original queries and extend each early report to depth m. -/
def Plan.pad (p : Plan m) : Plan m := p.padFrom (fun _ => 0) m

private theorem next_total {a : Fin m → ℕ} {t : ℕ} (ht : (∑ j, a j) + (t+1) = m)
    (i : Fin m) : (∑ j, bump a i j) + t = m := by
  have he : ∀ j, bump a i j = a j + if i = j then 1 else 0 := by
    intro j
    by_cases h : j = i
    · simp [h, bump]
    · simp [bump, h, Ne.symm h]
  simp_rw [he]
  simpa [sum_add_distrib, Nat.add_assoc, Nat.add_comm 1 t] using ht

private theorem fresh {a : Fin m → ℕ} {t : ℕ} (ht : (∑ j, a j) + (t+1) = m) :
    ∃ i, a i = 0 := by
  by_contra h
  have hle : (∑ _ : Fin m, 1) ≤ ∑ j, a j :=
    sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.mpr (fun hj => h ⟨j,hj⟩)
  simp at hle
  omega

private theorem finish_legal (z : ℝ) {a : Fin m → ℕ} {t N : ℕ} (hN : 0 < N)
    (ht : (∑ j, a j) + t = m) : (finish z t a).legal N a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    have h := fresh ht
    have hnext := ih (next_total ht h.choose)
    rw [finish, dite_eq_left h]
    exact ⟨Nat.succ_pos _, by rw [h.choose_spec]; exact hN, hnext, hnext⟩

private theorem Plan.padFrom_legal (p : Plan m) {a : Fin m → ℕ} {t N : ℕ}
    (hN : 0 < N) (hp : p.atMost N a t) (ht : (∑ j, a j) + t = m) :
    (p.padFrom a t).legal N a t := by
  induction p generalizing a t with
  | report z => exact finish_legal z hN ht
  | flip i p q ih₁ ih₂ =>
    obtain ⟨ht',hi,hp,hq⟩ := hp
    cases t with
    | zero => omega
    | succ t =>
      exact ⟨ht', hi, ih₁ hp (next_total ht i), ih₂ hq (next_total ht i)⟩

theorem Plan.pad_legal (p : Plan m) {N : ℕ} (hN : 0 < N) (hp : p.atMost N (fun _ => 0) m) :
    p.pad.legal N (fun _ => 0) m :=
  p.padFrom_legal hN hp (by simp)

private theorem finish_conditional (z : ℝ) (t : ℕ) (a : Fin m → ℕ)
    (d : Fin m → ℝ) (f : ℝ → ℝ) : (finish z t a).conditional d f = f z := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [finish]
    split
    · simp only [Plan.conditional, ih]
      ring
    · rfl

private theorem Plan.padFrom_conditional (p : Plan m) (a : Fin m → ℕ) (t : ℕ)
    (d : Fin m → ℝ) (f : ℝ → ℝ) :
    (p.padFrom a t).conditional d f = p.conditional d f := by
  induction p generalizing a t with
  | report z => exact finish_conditional z t a d f
  | flip i p q ih₁ ih₂ => simp only [padFrom, conditional, ih₁, ih₂]

theorem Plan.pad_conditional (p : Plan m) (d : Fin m → ℝ) (f : ℝ → ℝ) :
    p.pad.conditional d f = p.conditional d f :=
  p.padFrom_conditional _ _ d f

end ThresholdHC.Revisits.Envelope
end
