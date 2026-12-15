import ThresholdHC.Tilt.Age
import ThresholdHC.Tilt.Compare
import ThresholdHC.Tilt.Ratio
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stationary age after mixing the conditional survival laws

Use the normalized recurrence at each gap. The comparison with the
fair tilted survival law is linear, so integration preserves it.
-/

noncomputable section
namespace ThresholdHC.Tilt
open Finset MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def survivalMix (μ : Measure Ω) (b : ℕ → ℝ) (r : Ω → ℕ → ℝ) (N j : ℕ) :=
  ∫ a, tiltedSurvival (fun k => b k * r a k) N j ∂μ

theorem stationary_age (μ : Measure Ω) {N : ℕ} (hN : 0 < N)
    (b : ℕ → ℝ) (d : Ω → ℝ) (r : Ω → ℕ → ℝ)
    (hb : ∀ j < N, 0 < b j)
    (hrec : ∀ j : ℕ, (2*(j:ℝ)+2)*b (j+1) = (2*(j:ℝ)+1)*b j)
    (h0 : ∀ a, r a 0 = 1) (h1 : ∀ a, r a 1 = 1)
    (hp : ∀ a, ∀ j ≤ N, 0 ≤ r a j)
    (hr : ∀ a, ∀ j, 2 ≤ j → j ≤ N →
       r a j = r a (j-1)-alpha j*(d a)^2*r a (j-2))
    (hint : ∀ j < N, Integrable (fun a => tiltedSurvival (fun k => b k * r a k) N j) μ)
    (hs : 0 < ∑ j ∈ range N, survivalMix μ b r N j) :
    (∑ j ∈ range N, (j:ℝ)*survivalMix μ b r N j) /
      (∑ j ∈ range N, survivalMix μ b r N j) ≤ 0.363*N := by
  have hb' (j) (hj : j < N) := (hb j hj).le
  have hB : 0 < ∑ j ∈ range N, b j :=
    sum_pos (fun j hj => hb j (mem_range.mp hj)) (nonempty_range_iff.mpr hN.ne')
  obtain ⟨hm1, hm2⟩ := fair_moments hB hrec
  apply age_of_ratio hs (fairTilt_sum_pos hN hb' hB) _ (fair_age hN hb' hB hm1 hm2)
  intro i j hij hj
  have he := integral_mono ((hint j hj).mul_const (fairTilt b N i))
    ((hint i (lt_of_le_of_lt hij hj)).mul_const (fairTilt b N j))
    (fun a => tilt_pair hb hrec (h0 a) (h1 a) (hp a) (hr a) i j hij hj)
  simp only [integral_mul_const] at he
  exact he

end ThresholdHC.Tilt
end
