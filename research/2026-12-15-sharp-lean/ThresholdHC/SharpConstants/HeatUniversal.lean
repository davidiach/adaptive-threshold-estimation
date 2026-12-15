import ThresholdHC.SharpConstants.FiniteFlowCheck
import ThresholdHC.SharpConstants.FiniteFlowEarly
import ThresholdHC.SharpConstants.FiniteFlowLate
import ThresholdHC.SharpConstants.HeatPropagation
import ThresholdHC.SharpConstants.ResidualSum

/-!
# Uniform product bound for the uncapped heat walk

The first 400 exits are controlled together. From then on the residual
has the correct sign at every exit. The two polynomial barriers propagate
forever from the last row of the integer computation.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)

theorem heatSharp_exit_from_400 (n : ℕ) (hn : 400 ≤ n) : heatSharpExit n := by
  have h : FlowCheck.Sound FlowCheck.word := FlowCheck.valid
  rcases lt_or_ge n 1023 with he|he
  · exact h.late n hn he
  · exact HeatStrip.late_exit HeatStrip.rectangle_verified h.base n he

theorem heatSharp_pointwise {x : ℝ} (h₀ : 0 < x) (hx : x ≤ 1) :
    x*(heatSecond x + (72/625)*heatWork x) ≤ 12/25 := by
  have h : FlowCheck.Sound FlowCheck.word := FlowCheck.valid
  exact heatSharp_from_cutoff h₀ hx heatSharp_exit_from_400 (Residual.sum_nonpos h.early h₀ hx)

theorem heat_product_universal (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hi : Integrable (fun d : Gap => d.val⁻¹) μ) :
    (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
      (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  apply heatSharp_product μ hi
  exact ae_of_all _ fun d => heatSharp_pointwise (by linarith [d.property.1])
    (by linarith [d.property.2])

end ThresholdHC.SharpConstants
end
