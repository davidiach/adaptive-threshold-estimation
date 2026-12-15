import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.UniformPosterior

/-!
Sharp critical lower bound for uniform gaps. Both depth and number of
labels can be arbitrarily large at each expected-work budget.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal
open ThresholdHC.Tier6 (Gap modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (hu : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → gapCDF μ x = 2 * x)

include hu in
theorem uniform_critical_lower (R : ℝ → ℝ)
    (hR : ∀ᶠ B : ℝ in atTop, 0 ≤ R B ∧ ApproximableRisk μ B ((R B)^2)) :
    ENNReal.ofReal (davisAlpha/4) ≤
      liminf (fun B => ENNReal.ofReal (R B / modulus μ (1 / √B))) atTop := by
  obtain ⟨hi,hp,hd⟩ := uniform_gap_critical μ hu
  exact critical_lower_of_posterior μ hi hp hd davisAlpha_pos
    (uniform_posterior_bound μ hu) R hR

include hu in
theorem uniform_tree_minimax_lower :
    ENNReal.ofReal (davisAlpha/4) ≤
      liminf (fun B => ENNReal.ofReal (finiteTreeMinimax μ B / modulus μ (1 / √B))) atTop := by
  refine uniform_critical_lower μ hu _ ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with B hB
  exact finiteTreeMinimax_approximable μ hB

theorem uniform_tree_minimax_explicit :
    let ν := (2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume
    ENNReal.ofReal (davisAlpha/4) ≤
      liminf (fun B => ENNReal.ofReal
        (finiteTreeMinimax ν B / ((2 + log (B/4)) / √B))) atTop := by
  intro ν
  let _ : IsProbabilityMeasure ν := uniform_gap_probability
  have he : (fun B : ℝ => ENNReal.ofReal (finiteTreeMinimax ν B / modulus ν (1 / √B)))
      =ᶠ[atTop] (fun B => ENNReal.ofReal (finiteTreeMinimax ν B / ((2 + log (B/4)) / √B))) := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with B hB
    rw [modulus_uniform ν uniform_gap_cdf hB]
  rw [← liminf_congr he]
  exact uniform_tree_minimax_lower ν uniform_gap_cdf

include hu in
/-- Also covers unbounded stopping times satisfying the observed-prefix model. -/
theorem uniform_prefix_minimax_lower :
    ENNReal.ofReal (davisAlpha/4) ≤
      liminf (fun B => ENNReal.ofReal (prefixMinimax μ B / modulus μ (1 / √B))) atTop := by
  obtain ⟨hi,hp,hd⟩ := uniform_gap_critical μ hu
  exact prefixMinimax_critical μ hi hp hd davisAlpha_pos (uniform_posterior_bound μ hu)

end ThresholdHC.SharpConstants
end
