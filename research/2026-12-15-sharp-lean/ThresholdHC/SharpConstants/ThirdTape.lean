import ThresholdHC.SharpConstants.ThirdOptimal
import ThresholdHC.SharpConstants.UniversalRules

/-!
# Realizing the third score on observable stopped words

To measure the event of a natural exit at step n+1 it suffices to expose
the continuation bits and tape through any horizon strictly larger than
n+1. The probability below is independent of that horizon. Summing these
disjoint exit layers gives the countable, uncapped law used for the third
score. The auxiliary horizon does not truncate the estimator.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap)
open scoped Classical

private def thirdRecode (a : ℝ × ℝ) := (a.1,thirdZ a.1 (4*a.2))

private theorem thirdRecode_measurable : Measurable thirdRecode := by
  unfold thirdRecode thirdZ thirdP
  fun_prop

variable (μ : Measure Gap) {q : Gap → ℝ}

private theorem thirdLayer_apply {n N : ℕ} (hn : n+1 < N) (A : Set (ℝ × ℝ)) :
    thirdLayer μ q n A =
      balCallLaw μ q N {a | a.1 = (n:ℝ)+1 ∧ thirdRecode a ∈ A} := by
  let i : Fin N := ⟨n,by omega⟩
  have he : (N:ℝ) ≠ (n:ℝ)+1 := by exact_mod_cast hn.ne'
  rw [balCallLaw,Measure.finsetSum_apply,Fintype.sum_sum_type,Fintype.sum_sigma]
  have hcap : (∑ k : Fin (N+1),
      (ENNReal.ofReal (∫ d, balCallMix q N (.inr k) d ∂μ) •
        Measure.dirac (balCallPoint N (.inr k))) {a | a.1 = (n:ℝ)+1 ∧ thirdRecode a ∈ A}) = 0 := by
    simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,balCallPoint,he]
  rw [hcap,add_zero,sum_eq_single i]
  · rw [thirdLayer,Measure.finsetSum_apply,Finset.sum_range]
    refine sum_congr rfl fun k _ => ?_
    have hc : thirdRecode ((n:ℝ)+1,balS (n+1) k.val/4) =
        ((n:ℝ)+1,thirdZ (n+1:ℝ) (balS (n+1) k.val)) := by
      simp only [thirdRecode]
      rw [show 4*(balS (n+1) k.val/4)=balS (n+1) k.val by ring]
    simp only [i,Measure.smul_apply,Measure.dirac_apply,Set.indicator,Set.mem_ofPred_eq,
      balCallPoint,hc,true_and,balCallMix,balCallWeight,Pi.one_apply]
  · intro j _ hj
    have hne : (j.val:ℝ)+1 ≠ (n:ℝ)+1 := by
      intro h
      exact hj (Fin.ext (by exact_mod_cast add_right_cancel h))
    simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,balCallPoint,hne]
  · simp

variable [IsProbabilityMeasure μ] (hm : Measurable q)
    (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq

/-- Natural exit at time n+1 with the stated score, on a private seed
and an observable tape. This formula works at every longer horizon N. -/
theorem thirdLayer_tape {n N : ℕ} (hn : n+1 < N) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    thirdLayer μ q n A =
      ((balSeedLaw N).prod (binaryTapeLaw μ q))
        {a | heatFirst a.1 a.2 = n ∧
          ((n:ℝ)+1,thirdZ (n+1:ℝ) (balS (n+1) (heatHeads a.2 (n+1)))) ∈ A} := by
  have hs : MeasurableSet {a : ℝ × ℝ | a.1 = (n:ℝ)+1 ∧ thirdRecode a ∈ A} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter (thirdRecode_measurable hA)
  have hf : Measurable (fun a => ((heatTapeCost N a:ℝ),balTapeScore N a)) :=
    ((measurable_from_nat (f := fun m => (m:ℝ))).comp (measurable_heatTape N).1).prodMk
      (measurable_balTapeScore N)
  rw [thirdLayer_apply μ hn A,← balTape_map μ hm hq,Measure.map_apply hf hs]
  congr 1
  ext a
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  have he : (heatTapeCost N a:ℝ) = (n:ℝ)+1 ↔ heatFirst a.1 a.2 = n := by
    rw [← Nat.cast_one,← Nat.cast_add,Nat.cast_inj]
    unfold heatTapeCost
    omega
  rw [he]
  refine and_congr_right fun h => ?_
  have hc : heatTapeCost N a = n+1 := by unfold heatTapeCost; omega
  simp only [thirdRecode,balTapeScore,hc,Nat.cast_add,Nat.cast_one]
  rw [show 4*(balS (n+1) (heatHeads a.2 (n+1))/4) =
      balS (n+1) (heatHeads a.2 (n+1)) by ring]

/-- The probability law of the uncapped observable estimator, expressed
as the sum over its mutually exclusive finite stopping histories. -/
theorem thirdLaw_tape {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    thirdLaw μ q A = ∑' n : ℕ,
      ((balSeedLaw (n+2)).prod (binaryTapeLaw μ q))
        {a | heatFirst a.1 a.2 = n ∧
          ((n:ℝ)+1,thirdZ (n+1:ℝ) (balS (n+1) (heatHeads a.2 (n+1)))) ∈ A} := by
  rw [thirdLaw,Measure.sum_apply _ hA]
  exact tsum_congr fun n => thirdLayer_tape μ hm hq (by omega : n+1 < n+2) hA

end ThresholdHC.SharpConstants
end
