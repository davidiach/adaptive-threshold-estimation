import ThresholdHC.Universal.ReductionRetained
import ThresholdHC.Universal.RenewalVariance

/-!
# Mixtures of finite call distributions

The cost, score and stopping rule of one call are held fixed. Its
distribution may vary with the type drawn from a general population.
We integrate its masses first, then run the ordinary renewal experiment
with the resulting single finite law.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory Renewal Finset

/-- A measurable family of finite probability laws on the outcome of one call. -/
structure Family (Ω : Type*) [MeasurableSpace Ω] (α : Type) [Fintype α] where
  p : Ω → α → ℝ
  nonneg : ∀ a i, 0 ≤ p a i
  total : ∀ a, ∑ i, p a i = 1
  measurable : ∀ i, Measurable (fun a => p a i)

namespace Family
variable {Ω : Type*} [MeasurableSpace Ω] {α : Type} [Fintype α]
  (F : Family Ω α) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem integrable (i : α) : Integrable (fun a => F.p a i) μ := by
  apply (integrable_const (1:ℝ)).mono' (F.measurable i).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun a => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (F.nonneg a i), ← F.total a]
  exact single_le_sum (fun j _ => F.nonneg a j) (mem_univ i)

/-- Draw an independent fresh coin from the population and run a call. -/
def law (c : α → ℕ) (h : ∀ i, 0 < c i) : Law α where
  p i := ∫ a, F.p a i ∂μ
  c := c
  pos := h
  nonneg i := integral_nonneg (fun a => F.nonneg a i)
  total := by
    rw [← integral_finsetSum _ (fun i _ => F.integrable μ i)]
    simp [F.total]

/-- Every finite observable commutes with mixing. -/
theorem observable (c : α → ℕ) (h : ∀ i, 0 < c i) (f : α → ℝ) (g : Ω → ℝ)
    (hg : ∀ a, ∑ i, F.p a i * f i = g a) :
    Integrable g μ ∧ ∑ i, (F.law μ c h).p i * f i = ∫ a, g a ∂μ := by
  have he : g = fun a => ∑ i, F.p a i * f i := funext (fun a => (hg a).symm)
  rw [he]
  have hi (i : α) (_ : i ∈ (univ : Finset α)) :
      Integrable (fun a => F.p a i * f i) μ := (F.integrable μ i).mul_const (f i)
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  apply sum_congr rfl
  intro i _
  rw [integral_mul_const]
  rfl

end Family

variable {Ω : Type*} [MeasurableSpace Ω] {α : Type} [Fintype α]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- It suffices to check survival regularity of the mixed call, four
conditional moment identities on one call, and the two scalar comparisons.
No integrability hypotheses on the conditional moment functions are needed. -/
theorem family_bound (F : Family Ω α) (c : α → ℕ) (hc : ∀ i, 0 < c i) (z : α → ℝ)
    {m N : ℕ} {B : ℝ} (hb : 0 < B) (hP : B ≤ m+1) (hm : 14*N ≤ m+1)
    (hN : ∀ i, c i ≤ N)
    (hr : Regular N (F.law μ c hc).survival)
    {d s f C v v₁ : Ω → ℝ}
    (hd : Measurable d) (hs : Measurable s)
    (hd' : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)) (hs' : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1)
    (hwork : ∀ a, ∑ i, F.p a i * (c i:ℝ) = C a)
    (hmean : ∀ a, ∑ i, F.p a i * z i = (s a - s a * f a)/2)
    (h₂ : ∀ a, ∑ i, F.p a i * z i ^ 2 = v a)
    (h₃ : ∀ a, ∑ i, F.p a i * (z i ^ 2 * c i / N) = v₁ a)
    (tests : ∀ a,
      let K := (m+1:ℝ) / N
      let D := 1 + (((1+2/(N:ℝ))/3+0.003)/(K-2))
      let R := 1 / (K-3)
      let w := proxy 0.27 (C a) (D * v a + R * v₁ a)
      let T := f a ^ 2 / 4 + w^2 / (m+1:ℝ)
      T ≤ 0.5055^2 ∧ ((m:ℝ)+1)*d a ^ 2*T ≤ 0.5055^2) :
    retainedRisk (F.law μ c hc) z m (target μ s) ≤ (0.5055 * modulus μ B d)^2 := by
  have hN' : ∀ i, (F.law μ c hc).c i ≤ N := hN
  obtain ⟨hC,hC'⟩ := F.observable μ c hc (fun i => (c i:ℝ)) C hwork
  obtain ⟨hz,hz'⟩ := F.observable μ c hc z (fun a => (s a-s a*f a)/2) hmean
  obtain ⟨hv,hv'⟩ := F.observable μ c hc (fun i => z i^2) v h₂
  obtain ⟨hv₁,hv₁'⟩ := F.observable μ c hc (fun i => z i^2*c i/N) v₁ h₃
  have hi := (prob_parameters (μ := μ) hd hs hd' hs').1
  have hf : Integrable (fun a => s a * f a) μ := by
    have eq : (fun a => s a * f a) =
        fun a => s a - 2*((s a-s a*f a)/2) := by ext a; ring
    rw [eq]
    exact hi.sub (hz.const_mul 2)
  have he : (∑ i, (F.law μ c hc).p i * z i ^ 2 * (F.law μ c hc).c i / N) =
      ∫ a, v₁ a ∂μ := by
    rw [← hv₁']
    refine sum_congr rfl fun i _ => ?_
    change (F.law μ c hc).p i * z i ^ 2 * c i / N = _
    ring
  exact retained_bound (F.law μ c hc) z hb hP hN' (by omega) hd hs hd' hs'
    hf hC hv hv₁ hC' hz' hv' he
    ((F.law μ c hc).retained_variance z hN' hr hm) tests

end ThresholdHC.Universal.Reduction
end
