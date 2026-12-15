import ThresholdHC.SharpConstants.Attainment
import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.FiniteCalls
import ThresholdHC.SharpConstants.FlowLaw
import ThresholdHC.SharpConstants.TwoGaps

/-! Passing from the integer hard-budget bound to real-budget limits. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem finite_limits_of_upper (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)
    (hu : ∀ L : ℝ, (oneCoinDual μ).toReal < L →
      ∀ᶠ b : ℕ in atTop, L / (b:ℝ) ∈ hardTreeRiskSet μ (b:ℝ)) :
    let C := (oneCoinDual μ).toReal
    Tendsto (fun B => B * (finiteTreeMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (prefixMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (hardTreeMinimax μ B)^2) atTop (𝓝 C) := by
  intro C
  have hc : 0 < C := (oneCoin_finite_inverse_moment μ hI).2.1
  have he : ENNReal.ofReal C = oneCoinDual μ :=
    ENNReal.ofReal_toReal (oneCoinDual_lt_top μ hI).ne
  have h₁ (x : ℝ) (hx : x < C) :
      ∀ᶠ B in atTop, x < B * (finiteTreeMinimax μ B)^2 := by
    have hh := lt_of_lt_of_le (((ENNReal.ofReal_lt_ofReal_iff hc).mpr hx).trans_eq he)
      (oneCoinDual_le_liminf_finiteTreeMinimax μ)
    filter_upwards [eventually_lt_of_lt_liminf hh] with B hb
    exact lt_of_not_ge (fun he' => (not_le_of_gt hb) (ENNReal.ofReal_le_ofReal he'))
  have h₂ (x : ℝ) (hx : C < x) :
      ∀ᶠ B in atTop, B * (hardTreeMinimax μ B)^2 < x := by
    obtain ⟨L,hL,hx'⟩ := exists_between hx
    have ht : Tendsto (fun B : ℝ => L + L/(⌊B⌋₊:ℝ)) atTop (𝓝 L) := by
      simpa using ((tendsto_const_nhds (x := L)).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop (α := ℝ)))).const_add L
    filter_upwards [ht.eventually (Iio_mem_nhds hx'),
      tendsto_nat_floor_atTop.eventually (hu L hL), eventually_ge_atTop (1:ℝ)] with B hh hb hB
    have hp : (0:ℝ) < ⌊B⌋₊ := by exact_mod_cast (show 0 < ⌊B⌋₊ from Nat.le_floor (by simpa using hB))
    have hB' : 0 ≤ B := by linarith
    have hR : L/(⌊B⌋₊:ℝ) ∈ hardTreeRiskSet μ B := by
      obtain ⟨h,m,l,q,X,N,K,b,tree,cost,loss⟩ := hb
      exact ⟨h,m,l,q,X,N,K,b,tree,fun w => (cost w).trans (Nat.floor_le hB'),loss⟩
    calc
      _ ≤ B * (L/(⌊B⌋₊:ℝ)) := mul_le_mul_of_nonneg_left (hardTreeMinimax_sq_le μ hR) hB'
      _ ≤ ((⌊B⌋₊:ℝ)+1) * (L/(⌊B⌋₊:ℝ)) := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one B).le (div_nonneg (hc.trans hL).le hp.le)
      _ = L + L/(⌊B⌋₊:ℝ) := by rw [add_mul, mul_div_cancel₀ _ hp.ne', one_mul]
      _ < x := hh
  have hm : ∀ᶠ B : ℝ in atTop,
      B * (finiteTreeMinimax μ B)^2 ≤ B * (hardTreeMinimax μ B)^2 := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with B hb
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (finiteTreeMinimax_le_hardTreeMinimax μ hb) _) hb
  have hf : Tendsto (fun B => B * (finiteTreeMinimax μ B)^2) atTop (𝓝 C) := by
    refine tendsto_order.2 ⟨h₁, fun x hx => ?_⟩
    filter_upwards [hm,h₂ x hx] with B ha hb using ha.trans_lt hb
  refine ⟨hf, hf.congr' ?_, tendsto_order.2 ⟨fun x hx => ?_, h₂⟩⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with B hb
    rw [prefixMinimax_eq_finiteTreeMinimax μ hb]
  · filter_upwards [hm,h₁ x hx] with B ha hb using hb.trans_le ha

end ThresholdHC.SharpConstants
end

/-! The finite-moment upper bound of Theorem 2 over actual hard-budget
adaptive sampling trees. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter
open ThresholdHC.Tier6 (Gap)

theorem oneCoin_hard_upper (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) (L : ℝ) (hL : (oneCoinDual μ).toReal < L) :
    ∀ᶠ b : ℕ in atTop, L / (b:ℝ) ∈ hardTreeRiskSet μ (b:ℝ) := by
  obtain ⟨A,B,Z,h₀,hroot,ht,hflow,hcall⟩ := oneCoin_completed_upper μ hI
  filter_upwards [hcall L hL,eventually_ge_atTop 4] with b hb hb'
  obtain ⟨σ,hσ,C,Y,hc,hy,hp,_,hpath,hreal⟩ :=
    count_call_realization μ A B Z h₀ hroot hflow (N := b/4) (by omega)
  exact count_rule_hard_tree μ h₀ hroot ht hflow (b := b) (by omega) L
    (ENNReal.toReal_nonneg.trans hL.le) hb σ C Y hc hy hp hpath hreal

end ThresholdHC.SharpConstants
end

/-! # Finite inverse moments and the exact two-gap minimax example -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

theorem finite_inverse_minimax (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    let C := (oneCoinDual μ).toReal
    let invMean := ∫ d : Gap, (d:ℝ)⁻¹ ∂μ
    oneCoinDual μ < ⊤ ∧ 0 < C ∧ invMean^2 / 16 ≤ C ∧
    (C = invMean^2 / 16 ↔ ∃ d, μ = Measure.dirac d) ∧
    Tendsto (fun B => B * (finiteTreeMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (prefixMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (hardTreeMinimax μ B)^2) atTop (𝓝 C) := by
  obtain ⟨ht,hc,hb,he,_⟩ := oneCoin_finite_inverse_moment μ hI
  exact ⟨ht,hc,hb,he,finite_limits_of_upper μ hI (oneCoin_hard_upper μ hI)⟩

namespace TwoGaps

theorem minimax_exact :
    let C := (√(756/7769) + 1/5)^2 / (4 * (756/7769))
    Tendsto (fun B => B * (prefixMinimax law B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (hardTreeMinimax law B)^2) atTop (𝓝 C) := by
  have hi : Integrable (fun d : Gap => (d:ℝ)⁻¹) law := by
    unfold law
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  obtain ⟨_,_,_,_,_,hp,hh⟩ := finite_inverse_minimax law hi
  rw [dual_exact, ENNReal.toReal_ofReal (by have := j_pos; positivity)] at hp hh
  exact ⟨hp,hh⟩

end TwoGaps
end ThresholdHC.SharpConstants
end
