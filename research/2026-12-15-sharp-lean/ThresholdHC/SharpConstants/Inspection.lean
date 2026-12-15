import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.ClippedLower
import ThresholdHC.Tier6.HardPairModel

/-!
# Free inspection by dyadic rejection

Use the reciprocal-gap law only for the initial distribution on the
countable set of cells. Given a cell, every attempt draws a fresh gap
from the original measure. The joint mass at a fixed cell, a finite
number of rejections and a set of accepted gaps is computed explicitly.
The geometric series gives mass one on finite outcomes.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory Set
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)

def inspectMoment (μ : Measure Gap) : ℝ := ∫ d : Gap, (d:ℝ)⁻¹ ∂μ

def inspectGapLaw (μ : Measure Gap) : Measure Gap :=
  μ.withDensity (fun d => ENNReal.ofReal ((d:ℝ)⁻¹ / inspectMoment μ))

def inspectCell (k : ℕ) : Set Gap :=
  {d | (1/2:ℝ)^(k+1) < (d:ℝ) ∧ (d:ℝ) ≤ (1/2:ℝ)^k}

def inspectAccept (k : ℕ) : Gap → ℝ :=
  (inspectCell k).indicator (fun d => (1/2:ℝ)^(k+1) * (d:ℝ)⁻¹)

theorem inspectCell_measurable (k : ℕ) : MeasurableSet (inspectCell k) :=
  (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

theorem inspectAccept_measurable (k : ℕ) : Measurable (inspectAccept k) :=
  (measurable_const.mul measurable_subtype_coe.inv).indicator (inspectCell_measurable k)

theorem inspectAccept_range (k : ℕ) (d : Gap) : inspectAccept k d ∈ Icc (0:ℝ) 1 := by
  by_cases h : d ∈ inspectCell k
  · rw [inspectAccept, indicator_of_mem h, ← div_eq_mul_inv]
    exact ⟨div_nonneg (by positivity) d.property.1.le, (div_le_one d.property.1).mpr h.1.le⟩
  rw [inspectAccept, indicator_of_notMem h]
  exact ⟨le_rfl, zero_le_one⟩

private theorem inspectCell_cover : (⋃ k, inspectCell k) = univ := by
  apply eq_univ_of_forall
  intro d
  exact mem_iUnion.mpr (exists_nat_pow_near_of_lt_one d.property.1
    (by linarith [d.property.2]) (by norm_num : (0:ℝ) < 1/2) (by norm_num))

private theorem inspectCell_disjoint : Pairwise (fun i j => Disjoint (inspectCell i) (inspectCell j)) := by
  have hd {i j : ℕ} (h : i < j) : Disjoint (inspectCell i) (inspectCell j) := by
    refine disjoint_left.mpr fun d hi hj => ?_
    exact hi.1.not_ge (hj.2.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h))
  intro i j hij
  rcases hij.lt_or_gt with h | h
  · exact hd h
  exact (hd h).symm

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)

include hI in
theorem inspectMoment_pos : 0 < inspectMoment μ := by
  have h (d : Gap) : 1 ≤ (d:ℝ)⁻¹ := (one_le_inv₀ d.property.1).mpr (by linarith [d.property.2])
  exact lt_of_lt_of_le (by simp : (0:ℝ) < ∫ _d : Gap, (1:ℝ) ∂μ)
    (integral_mono (integrable_const _) hI h)

include hI in
theorem inspectGapLaw_probability : IsProbabilityMeasure (inspectGapLaw μ) := by
  have hp := inspectMoment_pos μ hI
  constructor
  rw [inspectGapLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.div_const (inspectMoment μ))
      (ae_of_all _ (fun d => div_nonneg (inv_nonneg.mpr d.property.1.le) hp.le)),
    integral_div]
  change ENNReal.ofReal (inspectMoment μ / inspectMoment μ) = 1
  rw [div_self hp.ne', ENNReal.ofReal_one]

include hI in
theorem inspectGapLaw_integral (g : Gap → ℝ) :
    (∫ d, g d ∂inspectGapLaw μ) = (∫ d : Gap, (d:ℝ)⁻¹ * g d ∂μ) / inspectMoment μ := by
  have hp := inspectMoment_pos μ hI
  rw [inspectGapLaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)), ← integral_div]
  refine integral_congr_ae (ae_of_all _ (fun d => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (inv_nonneg.mpr d.property.1.le) hp.le), smul_eq_mul]
  ring

include hI in
theorem inspectAttempt_mass (k : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    (∫ d in E, inspectAccept k d ∂μ) =
      (1/2:ℝ)^(k+1) * inspectMoment μ * (inspectGapLaw μ).real (E ∩ inspectCell k) := by
  have hp := inspectMoment_pos μ hI
  rw [inspectAccept, setIntegral_indicator (inspectCell_measurable k), integral_const_mul,
    ← integral_indicator_one (hE.inter (inspectCell_measurable k)), inspectGapLaw_integral μ hI]
  have h (s : Set Gap) :
      (fun d : Gap => (d:ℝ)⁻¹ * s.indicator (1 : Gap → ℝ) d) =
      s.indicator (fun d : Gap => (d:ℝ)⁻¹) := by
    funext d
    by_cases hd : d ∈ s <;> simp [hd]
  rw [h, integral_indicator (hE.inter (inspectCell_measurable k))]
  field_simp

include hI in
/-- Weights of the initial cell draw sum to one, including for atomic laws. -/
theorem inspectCell_weights :
    HasSum (fun k => (inspectGapLaw μ).real (inspectCell k)) 1 := by
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  have h := hasSum_integral_iUnion inspectCell_measurable inspectCell_disjoint
    ((integrable_const (μ := inspectGapLaw μ) (1:ℝ)).integrableOn)
  simpa only [inspectCell_cover, setIntegral_const, smul_eq_mul, mul_one, probReal_univ] using h

include hI in
/-- A cell of positive initial weight has positive success probability. -/
theorem inspectSuccess (k : ℕ) (hk : 0 < (inspectGapLaw μ).real (inspectCell k)) :
    0 < (∫ d, inspectAccept k d ∂μ) ∧ (∫ d, inspectAccept k d ∂μ) ≤ 1 := by
  constructor
  · have h := inspectAttempt_mass μ hI k MeasurableSet.univ
    rw [setIntegral_univ, univ_inter] at h
    rw [h]
    have hp := inspectMoment_pos μ hI
    positivity
  have hi := Integrable.of_mem_Icc 0 1 (inspectAccept_measurable k).aemeasurable
    (ae_of_all μ (inspectAccept_range k))
  exact (integral_mono hi (integrable_const _) (fun d => (inspectAccept_range k d).2)).trans_eq
    (by simp)

/-- Joint mass of choosing cell k, rejecting j fresh coins and accepting the
next gap in E. Only the choice of cell uses the reciprocal-gap law. -/
def inspectMass (k j : ℕ) (E : Set Gap) : ℝ :=
  (inspectGapLaw μ).real (inspectCell k) *
    (1 - ∫ d, inspectAccept k d ∂μ)^j * (∫ d in E, inspectAccept k d ∂μ)

include hI in
theorem inspect_cell_geometric (k : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    HasSum (fun j => inspectMass μ k j E) ((inspectGapLaw μ).real (E ∩ inspectCell k)) := by
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  by_cases hk : (inspectGapLaw μ).real (inspectCell k) = 0
  · have hz := measureReal_mono_null (inter_subset_right (s := E)) hk
    simp [inspectMass, hk, hz]
  have hk' : 0 < (inspectGapLaw μ).real (inspectCell k) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hk)
  obtain ⟨hl,hu⟩ := inspectSuccess μ hI k hk'
  have hg := hasSum_geometric_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self 1 hl)
  convert! ((hg.mul_left ((inspectGapLaw μ).real (inspectCell k))).mul_right
    (∫ d in E, inspectAccept k d ∂μ)) using 1
  have h := inspectAttempt_mass μ hI k MeasurableSet.univ
  rw [setIntegral_univ, univ_inter] at h
  have hp := inspectMoment_pos μ hI
  rw [sub_sub_cancel, h, inspectAttempt_mass μ hI k hE]
  field_simp

include hI in
/-- Countable mixture of the geometric rejection laws, on every Borel set. -/
theorem inspect_mixture {E : Set Gap} (hE : MeasurableSet E) :
    HasSum (fun k => ∑' j, inspectMass μ k j E) ((inspectGapLaw μ).real E) := by
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  have h := hasSum_integral_iUnion (fun k => hE.inter (inspectCell_measurable k))
    (fun i j hij => (inspectCell_disjoint hij).mono inter_subset_right inter_subset_right)
    ((integrable_const (μ := inspectGapLaw μ) (1:ℝ)).integrableOn)
  simp_rw [fun k => (inspect_cell_geometric μ hI k hE).tsum_eq]
  rw [← inter_iUnion, inspectCell_cover, inter_univ] at h
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using h

include hI in
/-- All the mass is carried by finite inspection counts. -/
theorem inspect_terminates : HasSum (fun k => ∑' j, inspectMass μ k j univ) 1 := by
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  simpa only [probReal_univ] using inspect_mixture μ hI MeasurableSet.univ

theorem inspectMass_nonneg (k j : ℕ) (E : Set Gap) : 0 ≤ inspectMass μ k j E := by
  have hi := Integrable.of_mem_Icc 0 1 (inspectAccept_measurable k).aemeasurable
    (ae_of_all μ (inspectAccept_range k))
  have hu : (∫ d, inspectAccept k d ∂μ) ≤ 1 :=
    (integral_mono hi (integrable_const _) (fun d => (inspectAccept_range k d).2)).trans_eq (by simp)
  exact mul_nonneg (mul_nonneg measureReal_nonneg (pow_nonneg (sub_nonneg.mpr hu) _))
    (integral_nonneg (fun d => (inspectAccept_range k d).1))

include hI in
/-- The order of summing over the cell and rejection count is immaterial. -/
theorem inspect_joint {E : Set Gap} (hE : MeasurableSet E) :
    HasSum (fun p : ℕ × ℕ => inspectMass μ p.1 p.2 E) ((inspectGapLaw μ).real E) := by
  have hm := inspect_mixture μ hI hE
  have hs : Summable (fun p : ℕ × ℕ => inspectMass μ p.1 p.2 E) :=
    (summable_prod_of_nonneg (fun _ => inspectMass_nonneg μ _ _ _)).mpr
      ⟨fun k => (inspect_cell_geometric μ hI k hE).summable, hm.summable⟩
  have ht := hs.hasSum
  rw [hs.tsum_prod] at ht
  rw [hm.tsum_eq] at ht
  exact ht

end ThresholdHC.SharpConstants
end

/-!
# Risk of the free-inspection estimator

After dyadic rejection the accepted gap has law `inspectGapLaw`.
The unknown kernel still chooses the sign conditional on that gap.
We read just the first coordinate of each resulting binary stream.
Independent repetition gives an exact second-moment identity, with
worst risk attained at the fair sign kernel.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory ProbabilityTheory Set Finset
open ThresholdHC.Tier6 (Gap signMean)

local notation "Tape" => ℕ → Bool

def inspectScore (μ : Measure Gap) (x : Tape) : ℝ :=
  if x 0 then inspectMoment μ / 4 else -(inspectMoment μ / 4)

def inspectEstimate (μ : Measure Gap) (b : ℕ) (ω : ℕ → Tape) : ℝ :=
  1/2 + (∑ i ∈ range b, inspectScore μ (ω i)) / b

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)

omit [IsProbabilityMeasure μ] in
theorem inspectScore_measurable : Measurable (inspectScore μ) :=
  Measurable.ite ((show Measurable (fun x : Tape => x 0) from measurable_pi_apply _) (measurableSet_singleton true))
    measurable_const measurable_const

include hI in
private theorem inspect_head_prob {q : Gap → ℝ} (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) :
    (binaryTapeLaw (inspectGapLaw μ) q).real {x | x 0 = true} =
      1/2 + (2*signMean μ q - 1) / inspectMoment μ := by
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  have he := binaryTapeLaw_word (inspectGapLaw μ) hm hq 1 (fun _ => true)
  have he' : (binaryTapeLaw (inspectGapLaw μ) q).real {x | x 0 = true} =
      wordLaw (inspectGapLaw μ) q 1 1 := by simpa using he
  rw [he', wordLaw, inspectGapLaw_integral μ hI]
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
  have hid : (fun d : Gap =>
      (d:ℝ)⁻¹ * (q d * (1/2+(d:ℝ)) + (1-q d) * (1/2-(d:ℝ)))) =
      fun d : Gap => (d:ℝ)⁻¹/2 + (2*q d - 1) := by
    funext d
    have hd := d.property.1
    field_simp
    ring
  have hi := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
  have hi2 : Integrable (fun d => 2*q d - 1) μ := (hi.const_mul 2).sub (integrable_const 1)
  rw [hid, integral_add (hI.div_const _) hi2,
    integral_div, integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  change (inspectMoment μ / 2 + (2*signMean μ q - 1)) / inspectMoment μ = _
  have hp := inspectMoment_pos μ hI
  field_simp

include hI in
theorem inspect_one_flip {q : Gap → ℝ} (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) :
    let P := binaryTapeLaw (inspectGapLaw μ) q
    MemLp (inspectScore μ) 2 P ∧
    (∫ x, inspectScore μ x ∂P) = signMean μ q - 1/2 ∧
    (∫ x, inspectScore μ x ^ 2 ∂P) = inspectMoment μ ^ 2 / 16 ∧
    variance (inspectScore μ) P = inspectMoment μ ^ 2 / 16 - (signMean μ q - 1/2)^2 := by
  intro P
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  let : IsProbabilityMeasure P := binaryTapeLaw_probability _ hm
  let S := {x : Tape | x 0 = true}
  have hs : MeasurableSet S := (show Measurable (fun x : Tape => x 0) from measurable_pi_apply _) (measurableSet_singleton true)
  have hp := inspectMoment_pos μ hI
  have hm2 : (∫ x, inspectScore μ x ^ 2 ∂P) = inspectMoment μ ^ 2 / 16 := by
    have he : (fun x => inspectScore μ x ^ 2) = fun _ => inspectMoment μ ^ 2 / 16 := by
      funext x
      unfold inspectScore
      split <;> ring
    rw [he, integral_const, probReal_univ, one_smul]
  have hl : MemLp (inspectScore μ) 2 P := by
    refine MemLp.of_bound (inspectScore_measurable μ).aestronglyMeasurable
      |inspectMoment μ / 4| (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs]
    unfold inspectScore
    split <;> simp
  have hmean : (∫ x, inspectScore μ x ∂P) = signMean μ q - 1/2 := by
    have he : inspectScore μ = fun x =>
        inspectMoment μ / 2 * S.indicator (1 : Tape → ℝ) x - inspectMoment μ / 4 := by
      funext x
      cases h : x 0 <;> simp [inspectScore, S, h]
      ring
    have ht : P.real S = _ := inspect_head_prob μ hI hm hq
    have hil : Integrable (fun x => inspectMoment μ / 2 * S.indicator (1 : Tape → ℝ) x) P :=
      ((integrable_const (1:ℝ)).indicator hs).const_mul _
    rw [he]
    dsimp only
    rw [integral_sub hil
      (integrable_const _), integral_const_mul, integral_indicator_one hs,
      integral_const, probReal_univ, one_smul, ht]
    field_simp
    ring
  refine ⟨hl, hmean, hm2, ?_⟩
  have hv : variance (inspectScore μ) P =
      (∫ x, inspectScore μ x ^ 2 ∂P) - (∫ x, inspectScore μ x ∂P)^2 := variance_eq_sub hl
  rw [hv, hm2, hmean]

include hI in
/-- Each of the b independent repetitions uses one charged flip. -/
theorem inspect_replication {q : Gap → ℝ} (hm : Measurable q)
    (hq : ∀ d, q d ∈ Icc (0:ℝ) 1) (b : ℕ) (hb : 0 < b) :
    let P := Measure.infinitePi (fun _ : ℕ => binaryTapeLaw (inspectGapLaw μ) q)
    MemLp (inspectEstimate μ b) 2 P ∧
    (∫ ω, inspectEstimate μ b ω ∂P) = signMean μ q ∧
    (∫ ω, (inspectEstimate μ b ω - signMean μ q)^2 ∂P) =
      (inspectMoment μ^2/16 - (signMean μ q - 1/2)^2) / b := by
  intro P
  let Q := binaryTapeLaw (inspectGapLaw μ) q
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  let : IsProbabilityMeasure Q := binaryTapeLaw_probability _ hm
  let : IsProbabilityMeasure P := by unfold P; infer_instance
  let T (ω : ℕ → Tape) := ∑ i ∈ range b, inspectScore μ (ω i)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨hl, hm₁, _, hv⟩ := inspect_one_flip μ hI hm hq
  obtain ⟨hm₂, hsum, hvar⟩ := budget_fixed_sum Q _ (inspectScore_measurable μ) hl b
  change MemLp T 2 P at hm₂
  change (∫ ω, T ω ∂P) = b * (∫ x, inspectScore μ x ∂Q) at hsum
  change variance T P = b * variance (inspectScore μ) Q at hvar
  change (∫ x, inspectScore μ x ∂Q) = _ at hm₁
  change variance (inspectScore μ) Q = _ at hv
  rw [hm₁] at hsum
  rw [hv, variance_eq_integral hm₂.aemeasurable, hsum] at hvar
  have he : inspectEstimate μ b = fun ω => 1/2 + T ω / b := rfl
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · have hh : MemLp (fun ω => T ω / b) 2 P := by
      simp only [div_eq_mul_inv]
      exact hm₂.mul_const _
    exact (memLp_const (1/2:ℝ)).add hh
  · rw [integral_add (integrable_const _) ((hm₂.integrable (by norm_num)).div_const _),
      integral_const, probReal_univ, one_smul, integral_div, hsum]
    field_simp
    ring
  · have ht : (fun ω => (1/2 + T ω / b - signMean μ q)^2) =
        fun ω => (T ω - b * (signMean μ q - 1/2))^2 / (b:ℝ)^2 := by
      funext ω
      field_simp
      ring
    rw [ht, integral_div, hvar]
    field_simp

include hI in
/-- Worst mean squared error for each positive integer budget. -/
theorem inspect_worst (b : ℕ) (hb : 0 < b) :
    IsGreatest {r : ℝ | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Icc (0:ℝ) 1) ∧
        r = ∫ ω, (inspectEstimate μ b ω - signMean μ q)^2
          ∂Measure.infinitePi (fun _ : ℕ => binaryTapeLaw (inspectGapLaw μ) q)}
      (inspectMoment μ^2 / (16*b)) := by
  constructor
  · let q := fun _ : Gap => (1/2:ℝ)
    have hm : Measurable q := measurable_const
    have hq (d : Gap) : q d ∈ Icc (0:ℝ) 1 := by norm_num [q]
    refine ⟨q, hm, hq, ?_⟩
    rw [(inspect_replication μ hI hm hq b hb).2.2, signMean]
    simp only [q, integral_const, probReal_univ, one_smul, sub_self, zero_pow (by decide : 2 ≠ 0),
      sub_zero, div_div]
  · rintro r ⟨q, hm, hq, rfl⟩
    rw [(inspect_replication μ hI hm hq b hb).2.2, ← div_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)

end ThresholdHC.SharpConstants
end
