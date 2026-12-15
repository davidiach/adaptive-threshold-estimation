import ThresholdHC.Universal.ReductionSmall
import ThresholdHC.Universal.Renewal

/-!
# Reduction for the retained mean

The law of a call is finite, but its underlying population law may
be arbitrary. Unbiased averaging applies to complete calls and the
reported value is clipped after shifting by 1/2.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory Renewal Finset

variable {α : Type} [Fintype α] (P : Law α) (z : α → ℝ)
  {m N : ℕ}

/-- Squared risk of the clipped average on the completed calls. -/
def retainedRisk (m : ℕ) (θ : ℝ) :=
  P.completed z m (m+1) (fun n u => (clip (1/2+u.2/n)-θ)^2)

/-- Expanding about the true mean removes the cross term even though
the number of completed calls is random. -/
theorem retained_risk (hN : ∀ a, P.c a ≤ N) (hm : N ≤ m)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    retainedRisk P z m θ ≤
      (1/2+P.mean z-θ)^2 + P.completed z m (m+1) (fun n u => (u.2/n-P.mean z)^2) := by
  let e := 1/2+P.mean z-θ
  have hh : ∀ a, P.c a ≤ m := fun a => (hN a).trans hm
  calc
    _ ≤ P.completed z m (m+1) (fun n u =>
          e^2 + (u.2/n-P.mean z)^2 + 2*e*(u.2/n-P.mean z)) := by
      refine P.completed_mono z hN hm fun n u _ _ _ _ => ?_
      apply (clip_sq hθ _).trans
      unfold e
      exact le_of_eq (by ring)
    _ = _ := by
      rw [P.completed_add, P.completed_add, P.completed_const z (Nat.lt_succ_self _),
        P.completed_mul, P.completed_sub, P.unbiased z hh le_rfl,
        P.completed_const z (Nat.lt_succ_self _), sub_self, mul_zero, add_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Recover the two moment terms used in the renewal bound. -/
theorem weighted_cost {v v₁ : Ω → ℝ} (hv : Integrable v μ) (hv₁ : Integrable v₁ μ)
    (h₂ : (∑ a, P.p a * z a ^ 2) = ∫ a, v a ∂μ)
    (h₃ : (∑ a, P.p a * z a ^ 2 * P.c a / N) = ∫ a, v₁ a ∂μ)
    (D R : ℝ) :
    (∑ a, P.p a * z a ^ 2 * (D + R * P.c a / N)) =
      ∫ a, D * v a + R * v₁ a ∂μ := by
  rw [integral_add (hv.const_mul _) (hv₁.const_mul _), integral_const_mul,
    integral_const_mul, ← h₂, ← h₃, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- Assume (4), the ordinary conditional moments and the scalar tests (5).
Their integrated conclusion is the 0.5055 guarantee for the actual clipped
estimator at every real B ≤ m+1. -/
theorem retained_bound {B D R : ℝ} (hb : 0 < B) (hP : B ≤ m+1)
    (hN : ∀ a, P.c a ≤ N) (hm : N ≤ m)
    {d s f c v v₁ : Ω → ℝ}
    (hd : Measurable d) (hs : Measurable s)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (hs' : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1)
    (hf : Integrable (fun a => s a * f a) μ) (hc : Integrable c μ)
    (hv : Integrable v μ) (hv₁ : Integrable v₁ μ)
    (hwork : P.cost = ∫ a, c a ∂μ)
    (hmean : P.mean z = ∫ a, (s a - s a * f a)/2 ∂μ)
    (h₂ : (∑ a, P.p a * z a ^ 2) = ∫ a, v a ∂μ)
    (h₃ : (∑ a, P.p a * z a ^ 2 * P.c a / N) = ∫ a, v₁ a ∂μ)
    (hvar : P.completed z m (m+1) (fun n u => (u.2/n-P.mean z)^2) ≤
      P.cost / (m+1:ℝ) * (∑ a, P.p a * z a ^ 2 * (D + R * P.c a / N)))
    (h : ∀ a, let w := proxy 0.27 (c a) (D * v a + R * v₁ a)
              let T := f a ^ 2 / 4 + w^2 / (m+1:ℝ)
              T ≤ 0.5055^2 ∧ ((m:ℝ)+1)*d a ^ 2*T ≤ 0.5055^2) :
    retainedRisk P z m (target μ s) ≤ (0.5055 * modulus μ B d)^2 := by
  obtain ⟨hi,_,hθ,_⟩ := prob_parameters (μ := μ) hd hs hd' hs'
  have he : 1/2+P.mean z-target μ s = -(∫ a, s a * f a / 2 ∂μ) := by
    rw [hmean, integral_div, integral_div, integral_sub hi hf, target]
    ring
  have hh : Integrable (fun a => D * v a + R * v₁ a) μ :=
    (hv.const_mul D).add (hv₁.const_mul R)
  have he' : Integrable (fun a => s a * f a / 2) μ := hf.div_const 2
  refine from_moments hb hP (by norm_num : (0:ℝ) < 0.27) (by norm_num : (0:ℝ) ≤ 0.5055)
    hd (fun a => (hd' a).1) he' hc hh ?_ ?_
  · rw [← hwork, ← weighted_cost P z hv hv₁ h₂ h₃]
    apply (retained_risk P z hN hm hθ).trans
    rw [he, neg_sq]
    exact add_le_add le_rfl hvar
  intro a
  have h₀ : (s a*f a/2)^2 ≤ f a ^ 2/4 := by
    have hu := mul_nonneg (sub_nonneg.mpr (hs' a).1) (sub_nonneg.mpr (hs' a).2)
    linarith only [mul_nonneg hu (sq_nonneg (f a))]
  have hl := add_le_add_left h₀
    (proxy 0.27 (c a) (D * v a + R * v₁ a) ^ 2 / (m+1:ℝ))
  exact ⟨hl.trans (h a).1,
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans (h a).2⟩

end ThresholdHC.Universal.Reduction
end
