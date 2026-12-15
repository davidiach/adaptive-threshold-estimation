import ThresholdHC.SharpConstants.FiniteMinimax
import ThresholdHC.SharpConstants.Unbiased

/-!
# Attainment with equality

A strict improvement in the one-call product would, by truncation and
replication, contradict the sharp hard-budget limit already proved.
The second moment V is the variance at fair signs, and upper bounds the
variance under every other sign law.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)
variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem optimal_count_law (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (A B Z : ℕ × ℕ → ℝ) (W V : ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      W * V = (oneCoinDual μ).toReal ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let ν := countCallLaw μ A q
        IsProbabilityMeasure ν ∧
        (∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
          orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i) ∧
        Integrable (fun x => (countDuration x:ℝ)) ν ∧ MemLp (countScore Z) 2 ν ∧
        (∫ x, (countDuration x:ℝ) ∂ν) = W ∧ (∫ x, countScore Z x ^ 2 ∂ν) = V ∧
        (∫ x, countScore Z x ∂ν) + 1/2 = signMean μ q ∧
        ν.map (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) =
        (branchLaw A true).map (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) := by
  obtain ⟨A,B,Z,W,V,h₀,hroot,ht,hflow,htrans,hv,hq⟩ := countCallLaw_witness μ hI
  refine ⟨A,B,Z,W,V,h₀,hroot,ht,hflow,htrans,le_antisymm hv ?_,hq⟩
  let q₀ : Gap → ℝ := fun _ => 1/2
  obtain ⟨hp,_,hi,hz,hw,hv',_,he⟩ := hq q₀ measurable_const (fun d => by unfold q₀;norm_num)
  have hc : ∀ x, 1 ≤ (countDuration x:ℝ) := fun x =>
    by exact_mod_cast (show 1 ≤ countDuration x from le_max_left _ _)
  have hw0 : 0 ≤ W := hw ▸ integral_nonneg (μ := countCallLaw μ A q₀)
    (f := fun x => (countDuration x:ℝ)) (fun _ => by positivity)
  have hv0 : 0 ≤ V := hv' ▸ integral_nonneg (μ := countCallLaw μ A q₀)
    (f := fun x => countScore Z x ^ 2) (fun _ => sq_nonneg _)
  have hlim := (finite_inverse_minimax μ hI).2.2.2.2.2.2
  by_contra! hbad
  obtain ⟨L,hL,hL'⟩ := exists_between hbad
  have contra : False := by
    have hu := budget_truncated_uniform (μ := countCallLaw μ A q₀) hc (measurable_of_countable _)
      hi (measurable_of_countable _) hz (L := L) (by rw [hw,hv',mul_comm];exact hL)
    obtain ⟨b,hb,hb',hlim⟩ :=
      (hu.and ((eventually_ge_atTop (4:ℕ)).and
      ((hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (lt_mem_nhds hL')))).exists
    obtain ⟨σ,hσ,C,Y,hc',hy,hp',_,hpath,hreal⟩ :=
      count_call_realization μ A B Z h₀ hroot hflow (N := b/4) (by omega)
    have hmem : L / (b:ℝ) ∈ hardTreeRiskSet μ (b:ℝ) := by
      refine count_rule_hard_tree μ h₀ hroot ht hflow (b := b) (by omega) L
        (le_trans (mul_nonneg hw0 hv0) hL.le) ?_ σ C Y hc' hy hp' hpath hreal
      intro q hm hq'
      obtain ⟨hp',hn,_,_,_,_,hmean,he'⟩ := hq q hm hq'
      refine ⟨hp',hn,?_⟩
      have H := hb _ (he'.trans he.symm) _ (signMean_mem μ hm hq') hmean
      simpa only [completedLoss,countCapped,completedCount,Nat.cast_min,Nat.cast_le] using H

    have hh := mul_le_mul_of_nonneg_left (hardTreeMinimax_sq_le μ hmem) (Nat.cast_nonneg b)
    rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] at hh
    exact (not_le_of_gt hlim) hh
  exact contra

end ThresholdHC.SharpConstants
end
