import Mathlib.Tactic.FieldSimp
import ThresholdHC.Universal.BalanceRegular
import ThresholdHC.Universal.RenewalLower

/-!
# Log-convexity and the fair-ratio bound

The three-term recurrence propagates positivity and a lower ratio
of 1/2. A second identity then propagates positivity of the consecutive
2×2 Hankel determinants. The resulting inequalities pass to mixtures.
-/

noncomputable section
namespace ThresholdHC.Universal

private theorem g_lower {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) :
    0 < g r n ∧ g r n ≤ 2*g r (n+1) := by
  induction n with
  | zero => norm_num [g_zero,g_one]
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right hr ih.1.le
    have h₂ : 0 ≤ g r (n+1) - r^2/2*g r n := by linarith only [ih.2, h₁]
    constructor
    · linarith only [ih.1, ih.2]
    · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n+2 by positivity)
      linear_combination -2 * g_two_step r n + ((n:ℝ)+1)*h₂

theorem g_pos {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) : 0 < g r n :=
  (g_lower hr n).1

theorem g_ratio {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) :
    (2*n+2:ℝ) * g r (n+1) ≤ (2*n+1:ℝ) * g r n := by
  cases n with
  | zero => norm_num [g_zero,g_one]
  | succ n =>
    push_cast
    have h := mul_nonneg (show (0:ℝ) ≤ (n+1:ℝ)*(r^2/4) by positivity) (g_pos hr n).le
    linarith only [g_two_step r n, h]

theorem g_convex {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) :
    g r (n+1)^2 ≤ g r (n+2)*g r n := by
  induction n with
  | zero =>
    have h := g_two_step r 0
    simp only [g_zero, g_one, Nat.cast_zero, Nat.zero_add] at h ⊢
    linarith only [h, hr]
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right hr (g_pos hr (n+1)).le
    have h₂ : r^2/4*g r (n+1) ≤ g r (n+2)/2 := by
      linarith only [h₁, (g_lower hr (n+1)).2]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (g_pos hr (n+1)).le
    have h := g_two_step r (n+1)
    push_cast at h
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n+2:ℝ)*(n+3:ℝ) by positivity)
    linear_combination ((n:ℝ)+1)*((n:ℝ)+3)*(r^2/4)*ih + h₃ -
      (n+2:ℝ)*g r (n+1)*h + (n+3:ℝ)*g r (n+2)*g_two_step r n

theorem g_test {r : ℝ} (hr : r^2 ≤ 1) (n : ℕ) (x : ℝ) :
    2*x*g r (n+1) ≤ x^2*g r n + g r (n+2) := by
  apply le_of_mul_le_mul_right _ (g_pos hr n)
  linear_combination sq_nonneg (x*g r n - g r (n+1)) + g_convex hr n

theorem g_neg (r : ℝ) (i : ℕ) : g (-r) i = g r i := by
  induction i using Nat.twoStepInduction with
  | zero => rw [g_zero,g_zero]
  | one => rw [g_one,g_one]
  | more n h₀ h₁ =>
    apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
    rw [g_two_step, g_two_step r, h₀, h₁, neg_sq]

private theorem ratio_mono {p : ℕ → ℝ} (hpos : ∀ i, 0 < p i)
    (hr : ∀ i : ℕ, (2*i+2:ℝ)*p (i+1) ≤ (2*i+1:ℝ)*p i) (i : ℕ) :
    p (i+1) ≤ p i := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*i+2 by positivity)
  linarith only [hr i, hpos i]

theorem g_le_one {r : ℝ} (hr : r^2 ≤ 1) (i : ℕ) : g r i ≤ 1 := by
  induction i with
  | zero => exact (g_zero r).le
  | succ i ih => exact (ratio_mono (g_pos hr) (g_ratio hr) i).trans ih

/-- Only affine tests in the uncapped survival function p are required.
Hence these hypotheses can be supplied by averaging the pointwise tests
over any law of the drift. -/
theorem g_mixture {N : ℕ} (hN : 0 < N) (p : ℕ → ℝ) (hz : p 0 = 1)
    (hpos : ∀ i, 0 < p i)
    (hr : ∀ i : ℕ, (2*i+2:ℝ)*p (i+1) ≤ (2*i+1:ℝ)*p i)
    (h : ∀ (i : ℕ) (x : ℝ), 2*x*p (i+1) ≤ x^2*p i + p (i+2)) :
    Renewal.Regular N (fun i => if i < N then p i else 0) := by
  have hc : Monotone (fun i : ℕ => p (i+1)/p i) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [div_le_div_iff₀ (hpos i) (hpos (i+1))]
    have hi := h i (p (i+1)/p i)
    have h₀ := hpos i
    field_simp at hi
    nlinarith only [hi]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hN,hz]
  · intro i hi
    simpa [hi] using hpos i
  · intro i hi
    simp [not_lt.mpr hi]
  · intro i
    by_cases hi : i+1 < N
    · simpa [hi, show i < N by omega] using ratio_mono hpos hr i
    · simp only [ite_eq_right hi]
      split
      · exact (hpos i).le
      · exact le_rfl
  · intro i
    by_cases hi : i+1 < N
    · simp only [hi, show i < N by omega, ite_true]
      exact hr i
    · simp only [ite_eq_right hi,mul_zero]
      split
      · exact mul_nonneg (by positivity) (hpos i).le
      · simp
  · intro i j hij hj
    simp only [hj, show i+1 < N by omega, show i < N by omega, show j < N by omega, ite_true]
    exact (div_le_div_iff₀ (hpos i) (hpos j)).mp (hc hij)

end ThresholdHC.Universal
end
