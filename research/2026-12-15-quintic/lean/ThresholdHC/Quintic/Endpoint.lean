import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation for the quintic risk bound

At a fixed cap and gap, the signed bias is affine in the parameter.
The scaled cost is constant and the weighted second moment is convex.
-/

noncomputable section
namespace ThresholdHC.Quintic

/-- The gapwise squared risk bound for signed bias f, scaled expected
cost a and scaled weighted second moment b. -/
def projected (k η f a b : ℝ) : ℝ :=
  (max 0 (|f|-η*(a-b)))^2/(1-k*η^2) + (a+b)^2/k

private theorem perspective {s t x x₁ x₂ d d₁ d₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hi : x ≤ s*x₁ + t*x₂)
    (hd : 0 < d) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (he : d = s*d₁ + t*d₂) :
    x^2/d ≤ s*(x₁^2/d₁) + t*(x₂^2/d₂) := by
  calc
    _ ≤ (s*x₁ + t*x₂)^2/d := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hi 2) hd.le
    _ ≤ _ := by
      rw [div_le_iff₀ hd, he]
      field_simp
      linarith only [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x₁*d₂ - x₂*d₁))]

theorem projected_convex {s t k k₁ k₂ η f f₁ f₂ a b b₁ b₂ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₁ : 0 < 1-k₁*η^2) (hd₂ : 0 < 1-k₂*η^2)
    (ek : k = s*k₁+t*k₂) (ef : f = s*f₁+t*f₂) (eb : b ≤ s*b₁+t*b₂) :
    projected k η f a b ≤ s*projected k₁ η f₁ a b₁ + t*projected k₂ η f₂ a b₂ := by
  have pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < s*x+t*y := by
    rcases lt_or_eq_of_le hs with H|H
    · exact add_pos_of_pos_of_nonneg (mul_pos H hx) (mul_nonneg ht hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hx.le) (mul_pos (by linarith) hy)
  have hk : 0 < k := ek.symm ▸ pos k₁ k₂ hk₁ hk₂
  have ed : 1-k*η^2 = s*(1-k₁*η^2)+t*(1-k₂*η^2) := by
    rw [ek]
    linarith only [hst]
  have hd : 0 < 1-k*η^2 := by rw [ed]; exact pos _ _ hd₁ hd₂
  have hsum : a+b ≤ s*(a+b₁)+t*(a+b₂) := by
    linarith only [eb, congrArg (fun z => z*a) hst]
  have hgate : max 0 (|f|-η*(a-b)) ≤ s*max 0 (|f₁|-η*(a-b₁))+t*max 0 (|f₂|-η*(a-b₂)) := by
    apply max_le (add_nonneg (mul_nonneg hs (le_max_left _ _)) (mul_nonneg ht (le_max_left _ _)))
    have hf : |f| ≤ s*|f₁|+t*|f₂| := by
      rw [ef]
      simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*f₁) (t*f₂)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht))
    linarith only [hf, mul_le_mul_of_nonneg_left eb hη, congrArg (fun z => z*η*a) hst]
  unfold projected
  linarith only [perspective hs ht (le_max_left _ _) hgate hd hd₁ hd₂ ed,
    perspective hs ht (add_nonneg ha hb) hsum hk hk₁ hk₂ ek]

theorem tangent {k K : ℝ} (hk : 0 < k) (hK : 0 < K) :
    (2*K-k)/K^2 ≤ 1/k := by
  field_simp
  linarith only [sq_nonneg (K-k)]

/-- Checking the two margins at each endpoint suffices. The resulting
interior bound has the required reciprocal for the large-gap branch. -/
theorem interpolate {s t k k₁ k₂ K η f f₁ f₂ a b b₁ b₂ u ρ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) (hη : 0 ≤ η) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₁ : 0 < 1-k₁*η^2) (hd₂ : 0 < 1-k₂*η^2)
    (ek : k = s*k₁+t*k₂) (ef : f = s*f₁+t*f₂) (eb : b ≤ s*b₁+t*b₂)
    (small₁ : projected k₁ η f₁ a b₁ ≤ ρ^2)
    (small₂ : projected k₂ η f₂ a b₂ ≤ ρ^2)
    (large₁ : u^2*projected k₁ η f₁ a b₁ ≤ ρ^2*((2*K-k₁)/K^2))
    (large₂ : u^2*projected k₂ η f₂ a b₂ ≤ ρ^2*((2*K-k₂)/K^2)) :
    projected k η f a b ≤ ρ^2 ∧ u^2*projected k η f a b ≤ ρ^2/k := by
  have hc := projected_convex hs ht hst hη ha hb hk₁ hk₂ hd₁ hd₂ ek ef eb
  have hk : 0 < k := by
    rw [ek]
    rcases lt_or_eq_of_le hs with H|H
    · exact add_pos_of_pos_of_nonneg (mul_pos H hk₁) (mul_nonneg ht hk₂.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs hk₁.le) (mul_pos (by linarith) hk₂)
  constructor
  · apply hc.trans
    linarith only [mul_le_mul_of_nonneg_left small₁ hs, mul_le_mul_of_nonneg_left small₂ ht,
      congrArg (fun z => z*ρ^2) hst]
  calc
    _ ≤ s*(ρ^2*((2*K-k₁)/K^2)) + t*(ρ^2*((2*K-k₂)/K^2)) := by
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg u),
        mul_le_mul_of_nonneg_left large₁ hs, mul_le_mul_of_nonneg_left large₂ ht]
    _ = ρ^2*((2*K-k)/K^2) := by
      rw [ek]
      simp only [div_eq_mul_inv]
      linarith only [congrArg (fun z => z*ρ^2*(2*K)*(K^2)⁻¹) hst]
    _ ≤ _ := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (tangent hk hK) (sq_nonneg ρ)

end ThresholdHC.Quintic
