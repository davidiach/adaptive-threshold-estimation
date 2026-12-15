import ThresholdHC.Universal.ReductionLaw
import ThresholdHC.Universal.ReductionTests
import ThresholdHC.Universal.BalanceIncrements
import ThresholdHC.Universal.RenewalMixture

/-!
# The independent one-call distribution at an arbitrary gap law

The gap d and sign mean s may be dependent. Each call starts afresh.
Given d and s, its observable outcome has the explicit mixture of the
two finite balance-walk laws for signed drifts 2d and −2d.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open MeasureTheory Renewal Moments Finset

/-- Conditional mass of an observable call outcome. -/
def mixedMass (N : ℕ) (d s : ℝ) (i : Outcome N) :=
  ((1+s)/2)*p N (2*d) i + ((1-s)/2)*p N (-(2*d)) i

theorem mixedMass_total (N : ℕ) (d s : ℝ) : ∑ i, mixedMass N d s i = 1 := by
  unfold mixedMass
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, p_total, p_total]
  ring

theorem mixedMass_eval (N : ℕ) (d s : ℝ) (f : Outcome N → ℝ) :
    ∑ i, mixedMass N d s i * f i =
      ((1+s)/2)*(∑ i, p N (2*d) i*f i) +
      ((1-s)/2)*(∑ i, p N (-(2*d)) i*f i) := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold mixedMass; ring

theorem cost_neg (r : ℝ) (N : ℕ) : cost (-r) N = cost r N := by
  simp only [cost, g_neg]

theorem age_neg (r : ℝ) (N : ℕ) : age (-r) N = age r N := by
  simp only [age, g_neg]

theorem bonus_neg (r a : ℝ) (N : ℕ) : bonus (-r) a N = bonus r a N := by
  simp only [bonus, g_neg]

theorem mixedMass_cost (N : ℕ) (d s : ℝ) :
    ∑ i, mixedMass N d s i * (c N i:ℝ) = cost (2*d) N := by
  rw [mixedMass_eval, mean_c, mean_c, cost_neg]
  ring

theorem mixedMass_tail (N : ℕ) (d s : ℝ) (j : ℕ) :
    ∑ i, mixedMass N d s i * (if j < c N i then 1 else 0) =
      if j < N then g (2*d) j else 0 := by
  rw [mixedMass_eval, p_tail, p_tail, g_neg]
  ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An arbitrary population on an underlying probability space. No sorting,
stratification or regularity of the distribution of gaps is needed. -/
structure Population (Ω : Type*) [MeasurableSpace Ω] where
  d : Ω → ℝ
  s : Ω → ℝ
  hd : Measurable d
  hs : Measurable s
  gap : ∀ a, d a ∈ Set.Ioc (0:ℝ) (1/2)
  sign : ∀ a, s a ∈ Set.Icc (-1:ℝ) 1

variable (A : Population Ω)

def Population.family (N : ℕ) : Family Ω (Outcome N) where
  p a := mixedMass N (A.d a) (A.s a)
  nonneg a i := by
    have hr := gap_drift_sq (A.gap a)
    obtain ⟨hl,hu⟩ := A.sign a
    exact add_nonneg
      (mul_nonneg (by linarith : 0 ≤ (1+A.s a)/2) (p_nonneg N hr i))
      (mul_nonneg (by linarith : 0 ≤ (1-A.s a)/2)
        (p_nonneg N (by rw [neg_sq]; exact hr) i))
  total a := mixedMass_total N (A.d a) (A.s a)
  measurable i := by
    have hd : Measurable (fun a => 2 * A.d a) := measurable_const.mul A.hd
    have hp := (continuous_p N i).measurable
    exact (((measurable_const.add A.hs).div_const _).mul (hp.comp hd)).add
      (((measurable_const.sub A.hs).div_const _).mul (hp.comp hd.neg))

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def Population.law {N : ℕ} (hN : 0 < N) : Law (Outcome N) :=
  (A.family N).law μ (c N) (c_pos hN)

theorem Population.survival {N : ℕ} (hN : 0 < N) :
    (A.law μ hN).survival =
      fun j => if j < N then ∫ a, g (2*A.d a) j ∂μ else 0 := by
  funext j
  have he := ((A.family N).observable μ (c N) (c_pos hN)
    (fun i => if j < c N i then 1 else 0)
    (fun a => if j < N then g (2*A.d a) j else 0)
    (fun a => mixedMass_tail N (A.d a) (A.s a) j)).2
  simp only [Law.survival, Law.tail, zero_le, true_and, zero_add]
  by_cases hj : j < N
  · simp only [hj, ↓reduceIte] at he ⊢
    exact he
  · simp only [hj, ↓reduceIte, integral_zero] at he ⊢
    exact he

theorem Population.regular {N : ℕ} (hN : 0 < N) : Regular N (A.law μ hN).survival := by
  rw [A.survival μ hN]
  exact mixed_regular μ hN A.d A.hd A.gap

end ThresholdHC.Universal.Reduction
end
