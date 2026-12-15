import ThresholdHC.Revisits.CapTape

/-!
# State for a sampler that may return to any label

The strong and weak drifts are r and η. Four vectors store the two
pure likelihoods on each label for each choice of sign. The sampler
only sees its past actions and outcomes.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open Finset

/-- A deterministic decision tree, obtained by fixing a private seed.
Every node may choose any label, including an earlier label. -/
inductive Plan (m : ℕ) where
  | report : ℝ → Plan m
  | flip : Fin m → Plan m → Plan m → Plan m

variable {m N t : ℕ} {a : Fin m → ℕ} {r η : ℝ}

/-- The cap is checked separately on every outcome branch. -/
def Plan.legal (N : ℕ) : Plan m → (Fin m → ℕ) → ℕ → Prop
  | .report _, _, t => t = 0
  | .flip i p q, a, t => 0 < t ∧ a i < N ∧
      p.legal N (bump a i) (t-1) ∧ q.legal N (bump a i) (t-1)

/-- The label counts and likelihoods at any reachable node. -/
structure Prefix (m N t : ℕ) (r η : ℝ) (a : Fin m → ℕ) (x y u v : Fin m → ℝ) : Prop where
  total : (∑ i, a i) + t = m
  cap : ∀ i, a i ≤ N
  xpos : ∀ i, 0 ≤ x i
  ypos : ∀ i, 0 ≤ y i
  pair : ∀ i, x i * y i = (1-r^2)^(a i)
  weakP : ∀ i, (1-η)^(a i) ≤ u i
  weakQ : ∀ i, (1-η)^(a i) ≤ v i

theorem start (m N : ℕ) (r η : ℝ) :
    Prefix m N m r η (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  constructor <;> simp

private theorem update_sum (a : Fin m → ℕ) (i : Fin m) :
    ∑ j, bump a i j = (∑ j, a j) + 1 := by
  have he : ∀ j, bump a i j = a j + if i = j then 1 else 0 := by
    intro j
    by_cases h : j = i
    · simp [h, bump]
    · simp [bump, h, Ne.symm h]
  simp_rw [he]
  simp [sum_add_distrib]

variable {x y u v : Fin m → ℝ}

theorem Prefix.next (s : Prefix m N (t+1) r η a x y u v) (i : Fin m) (hi : a i < N)
    (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ η) (he' : η ≤ 1)
    {d e : ℝ} (hd : d = r ∨ d = -r) (heq : e = η ∨ e = -η) :
    Prefix m N t r η (bump a i) (up x i d) (up y i (-d)) (up u i e) (up v i (-e)) := by
  have hd₁ : 0 ≤ 1 + d := by rcases hd with h|h <;> linarith
  have hd₂ : 0 ≤ 1 + -d := by rcases hd with h|h <;> linarith
  have he₁ : 1-η ≤ 1 + e := by rcases heq with h|h <;> linarith
  have he₂ : 1-η ≤ 1 + -e := by rcases heq with h|h <;> linarith
  have hstep : (1+d)*(1+ -d) = 1-r^2 := by rcases hd with h|h <;> rw [h] <;> ring
  have he₀ := sub_nonneg.mpr he'
  have hu := (pow_nonneg he₀ (a i)).trans (s.weakP i)
  have hv := (pow_nonneg he₀ (a i)).trans (s.weakQ i)
  constructor
  · rw [update_sum]
    have := s.total
    omega
  · intro j
    by_cases h : j = i
    · simpa [bump, h] using (show a i + 1 ≤ N from hi)
    · simpa [bump, h] using s.cap j
  · intro j
    by_cases h : j = i
    · simpa [up, h] using mul_nonneg (s.xpos i) hd₁
    · simpa [up, h] using s.xpos j
  · intro j
    by_cases h : j = i
    · simpa [up, h] using mul_nonneg (s.ypos i) hd₂
    · simpa [up, h] using s.ypos j
  · intro j
    by_cases h : j = i
    · simp only [h, up, bump, Function.update_self]
      rw [pow_succ _ (a i)]
      rw [mul_mul_mul_comm, hstep, s.pair]
    · simpa [up, bump, h] using s.pair j
  · intro j
    by_cases h : j = i
    · simp only [h, up, bump, Function.update_self]
      rw [pow_succ _ (a i)]
      exact mul_le_mul (s.weakP i) he₁ he₀ hu
    · simpa [up, bump, h] using s.weakP j
  · intro j
    by_cases h : j = i
    · simp only [h, up, bump, Function.update_self]
      rw [pow_succ _ (a i)]
      exact mul_le_mul (s.weakQ i) he₂ he₀ hv
    · simpa [up, bump, h] using s.weakQ j

end ThresholdHC.Revisits.Envelope
end
