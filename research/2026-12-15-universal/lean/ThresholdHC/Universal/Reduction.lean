import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a one-coin comparison to a bound uniform in the gap law

The population can be any probability space. Its signed mean function
s takes values in [-1,1] and d is the absolute gap in (0,1/2]. This covers
a random sign of mean s as well as deterministic signs. The one-gap
tests use a proxy P ≥ B, so the budget B need not be an integer.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory

def weight (B d : ℝ) : ℝ := min 1 (1/(d*Real.sqrt B))

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_sq {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    (clip x-θ)^2 ≤ (x-θ)^2 := by
  obtain ⟨hl,hu⟩ := hθ
  unfold clip
  rcases le_total x 0 with hx|hx
  · rw [max_eq_left hx, min_eq_right zero_le_one]
    nlinarith only [sq_nonneg x, mul_nonpos_of_nonpos_of_nonneg hx hl]
  rw [max_eq_right hx]
  rcases le_total x 1 with hm|hm
  · rw [min_eq_right hm]
  rw [min_eq_left hm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_right hm _) _

theorem weight_nonneg {d : ℝ} (hd : 0 ≤ d) (B : ℝ) : 0 ≤ weight B d :=
  le_min zero_le_one (by positivity)

/-- Translate the two tests (5) into the one-gap RMS comparison. -/
theorem one_gap {ρ B P d T : ℝ} (hb : 0 < B) (hP : B ≤ P) (hd : 0 < d)
    (ht : 0 ≤ T) (h₁ : T ≤ ρ^2) (h₂ : P*d^2*T ≤ ρ^2) :
    T ≤ (ρ*weight B d)^2 := by
  unfold weight
  rcases le_total 1 (1/(d*Real.sqrt B)) with h|h
  · rw [min_eq_left h, mul_one]
    exact h₁
  rw [min_eq_right h, ← div_eq_mul_one_div, div_pow, mul_pow, Real.sq_sqrt hb.le,
    le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_right hP (mul_nonneg (sq_nonneg d) ht)
  linarith only [he, h₂]

/-- A support plane for the two-dimensional norm with scale P. -/
theorem supporting {u v x y W P : ℝ} (hp : 0 < P) (hw : 0 ≤ W)
    (h : x^2 + y^2/P ≤ W^2) :
    u*x + (v/P)*y ≤ Real.sqrt (u^2+v^2/P) * W := by
  have hh : 0 ≤ u^2+v^2/P := by positivity
  have hl : (u*x + (v/P)*y)^2 ≤ (Real.sqrt (u^2+v^2/P) * W)^2 := by
    rw [mul_pow, Real.sq_sqrt hh]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hh)
    have hid : (u^2+v^2/P)*(x^2+y^2/P) =
        (u*x+(v/P)*y)^2 + (u*y-v*x)^2/P := by
      field_simp
      ring
    rw [hid]
    exact le_add_of_nonneg_right (by positivity)
  exact le_of_sq_le_sq hl (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def modulus (μ : Measure Ω) (B : ℝ) (d : Ω → ℝ) : ℝ :=
  ∫ a, weight B (d a) ∂μ

def target (μ : Measure Ω) (s : Ω → ℝ) : ℝ :=
  (1 + ∫ a, s a ∂μ)/2

theorem weight_integrable {d : Ω → ℝ} (hd : Measurable d) (hd₀ : ∀ a, 0 < d a) (B : ℝ) :
    Integrable (fun a => weight B (d a)) μ := by
  refine (integrable_const (1:ℝ)).mono' ?_ (Filter.Eventually.of_forall ?_)
  · exact (measurable_const.min (measurable_const.div (hd.mul measurable_const))).aestronglyMeasurable
  intro a
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg (hd₀ a).le B)]
  exact min_le_left _ _

/-- Two scalar comparisons at every gap imply the mixed-law guarantee.
The error and the second coordinate can have either sign. -/
theorem mixed {d x y : Ω → ℝ} {B P ρ : ℝ}
    (hb : 0 < B) (hP : B ≤ P) (hρ : 0 ≤ ρ) (hd : Measurable d) (hd₀ : ∀ a, 0 < d a)
    (hx : Integrable x μ) (hy : Integrable y μ)
    (h : ∀ a, x a ^ 2 + y a ^ 2 / P ≤ ρ^2 ∧
        P * d a ^ 2 * (x a ^ 2 + y a ^ 2 / P) ≤ ρ^2) :
    (∫ a, x a ∂μ)^2 + (∫ a, y a ∂μ)^2 / P ≤ (ρ * modulus μ B d)^2 := by
  have hp := hb.trans_le hP
  let u := ∫ a, x a ∂μ
  let v := ∫ a, y a ∂μ
  let r := Real.sqrt (u^2+v^2/P)
  have he : r^2 = u^2+v^2/P := Real.sq_sqrt (by positivity)
  have hw : Integrable (fun a => weight B (d a)) μ := weight_integrable hd hd₀ B
  have hn : 0 ≤ modulus μ B d := integral_nonneg fun a => weight_nonneg (hd₀ a).le B
  have h₁ : (∫ a, u*x a + (v/P)*y a ∂μ) ≤
      ∫ a, (r*ρ)*weight B (d a) ∂μ := by
    refine integral_mono ((hx.const_mul _).add (hy.const_mul _)) (hw.const_mul _) ?_
    intro a
    change u*x a + (v/P)*y a ≤ r*ρ*weight B (d a)
    rw [mul_assoc]
    exact supporting hp (mul_nonneg hρ (weight_nonneg (hd₀ a).le B))
      (one_gap hb hP (hd₀ a) (by positivity) (h a).1 (h a).2)
  rw [integral_add (hx.const_mul u) (hy.const_mul (v/P)), integral_const_mul,
    integral_const_mul, integral_const_mul] at h₁
  change u*u + v/P*v ≤ r*ρ*modulus μ B d at h₁
  have h₂ : r*r ≤ r*(ρ*modulus μ B d) := by
    rw [← sq, he, ← mul_assoc]
    convert h₁ using 1
    ring
  change u^2+v^2/P ≤ _
  rw [← he]
  rcases (Real.sqrt_nonneg (u^2+v^2/P)).eq_or_lt with hz|hz
  · change 0 = r at hz
    rw [← hz, zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_mul_le_mul_left h₂ hz) _

/-- The arithmetic-geometric mean bound in (4), before averaging over the law. -/
def proxy (β c v : ℝ) := (β*c + v/β)/2

theorem proxy_product {β : ℝ} (hβ : 0 < β) (c v : ℝ) : c*v ≤ proxy β c v ^ 2 := by
  have he : proxy β c v ^ 2 = c*v + ((β*c-v/β)/2)^2 := by
    unfold proxy
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem proxy_integrable {c v : Ω → ℝ} (hc : Integrable c μ) (hv : Integrable v μ) (β : ℝ) :
    Integrable (fun a => proxy β (c a) (v a)) μ :=
  ((hc.const_mul β).add (hv.div_const β)).div_const 2

omit [IsProbabilityMeasure μ] in
theorem proxy_integral {c v : Ω → ℝ} (hc : Integrable c μ) (hv : Integrable v μ) (β : ℝ) :
    (∫ a, proxy β (c a) (v a) ∂μ) = proxy β (∫ a, c a ∂μ) (∫ a, v a ∂μ) := by
  unfold proxy
  rw [integral_div, integral_add (hc.const_mul β) (hv.div_const β), integral_const_mul,
    integral_div]

/-- Reduction from integrated moments to the two scalar comparisons.
Here v denotes D₁ times the second moment plus R times the cost-weighted
second moment and x denotes the conditional signed bias. -/
theorem from_moments {d x c v : Ω → ℝ} {B P β ρ L : ℝ}
    (hb : 0 < B) (hP : B ≤ P) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hd : Measurable d) (hd₀ : ∀ a, 0 < d a)
    (hx : Integrable x μ) (hc : Integrable c μ) (hv : Integrable v μ)
    (hrisk : L ≤ (∫ a, x a ∂μ)^2 + (∫ a, c a ∂μ) / P * (∫ a, v a ∂μ))
    (h : ∀ a, let D := x a ^ 2 + proxy β (c a) (v a) ^ 2 / P
              D ≤ ρ^2 ∧ P*d a ^ 2*D ≤ ρ^2) :
    L ≤ (ρ * modulus μ B d)^2 := by
  have hp := hb.trans_le hP
  have ha := mixed hb hP hρ hd hd₀ hx (proxy_integrable hc hv β) h
  rw [proxy_integral hc hv] at ha
  apply hrisk.trans
  rw [div_mul_eq_mul_div]
  exact (add_le_add_right
    (div_le_div_of_nonneg_right (proxy_product hβ _ _) hp.le) _).trans ha

end ThresholdHC.Universal.Reduction
end
