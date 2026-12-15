import ThresholdHC.SharpConstants.Inspection

/-!
# Realizing the inspection law on an independent stream

The seed consists of a discrete cell and an independent uniform mark
for every fresh gap. An acceptance is the first mark no larger than the
specified acceptance probability. Its gap is the input to the one-flip
procedure.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)

local notation "𝓤" => (volume.restrict (Set.Ioc (0 : ℝ) 1))
local notation "Stream" => ℕ → Gap × ℝ

private theorem inspect_uniform_probability : IsProbabilityMeasure 𝓤 := ⟨by simp⟩
attribute [local instance] inspect_uniform_probability

def inspectTrial (k : ℕ) (E : Set Gap) : Set (Gap × ℝ) :=
  {z | z.1 ∈ E ∧ z.2 ≤ inspectAccept k z.1}

def inspectFirst (k j : ℕ) (E : Set Gap) : Set (Stream) :=
  {ω | (∀ i < j, ω i ∉ inspectTrial k univ) ∧ ω j ∈ inspectTrial k E}

def inspectCellLaw (μ : Measure Gap) : Measure ℕ :=
  Measure.sum (fun k => ENNReal.ofReal ((inspectGapLaw μ).real (inspectCell k)) • Measure.dirac k)

def inspectSource (μ : Measure Gap) : Measure (ℕ × (Stream)) :=
  (inspectCellLaw μ).prod (Measure.infinitePi (fun _ : ℕ => μ.prod 𝓤))

private theorem inspectTrial_measurable (k : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    MeasurableSet (inspectTrial k E) :=
  (measurable_fst hE).inter (measurableSet_le measurable_snd
    ((inspectAccept_measurable k).comp measurable_fst))

private theorem inspectFirst_measurable (k j : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    MeasurableSet (inspectFirst k j E) := by
  unfold inspectFirst
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_) ?_
  · exact (show Measurable (fun ω : Stream => ω i) from measurable_pi_apply _) (inspectTrial_measurable k MeasurableSet.univ).compl
  · exact (show Measurable (fun ω : Stream => ω j) from measurable_pi_apply _) (inspectTrial_measurable k hE)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)

private theorem inspectTrial_prob (k : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    (μ.prod 𝓤).real (inspectTrial k E) = ∫ d in E, inspectAccept k d ∂μ := by
  have hm := inspectTrial_measurable k hE
  rw [← integral_indicator_one hm, integral_prod _
    (show Integrable ((inspectTrial k E).indicator (1 : Gap × ℝ → ℝ)) (μ.prod 𝓤) from
      (integrable_const (1:ℝ)).indicator hm), ← integral_indicator hE]
  apply integral_congr_ae
  refine ae_of_all _ fun d => ?_
  dsimp only
  rw [show (fun u => (inspectTrial k E).indicator (1 : Gap × ℝ → ℝ) (d,u)) =
      (Prod.mk d ⁻¹' inspectTrial k E).indicator (1 : ℝ → ℝ) by rfl,
    integral_indicator_one (measurable_prodMk_left hm)]
  by_cases hd : d ∈ E
  · rw [indicator_of_mem hd, show Prod.mk d ⁻¹' inspectTrial k E = Iic (inspectAccept k d) by
      ext u; simp [inspectTrial,hd], measureReal_restrict_apply measurableSet_Iic]
    have h := inspectAccept_range k d
    rw [show Iic (inspectAccept k d) ∩ Ioc 0 1 = Ioc 0 (inspectAccept k d) by
      ext u; exact ⟨fun hu => ⟨hu.2.1,hu.1⟩,fun hu => ⟨hu.2,hu.1,hu.2.trans h.2⟩⟩,
      Real.volume_real_Ioc_of_le h.1, sub_zero]
  · rw [indicator_of_notMem hd, show Prod.mk d ⁻¹' inspectTrial k E = ∅ by
      ext u; simp [inspectTrial,hd], measureReal_empty]

private theorem inspectFirst_prob (k j : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    (Measure.infinitePi (fun _ : ℕ => μ.prod 𝓤)).real (inspectFirst k j E) =
      (1 - ∫ d, inspectAccept k d ∂μ)^j * (∫ d in E, inspectAccept k d ∂μ) := by
  let U := fun i : ℕ => if i = j then inspectTrial k E else (inspectTrial k univ)ᶜ
  have hm (i : ℕ) (_ : i ∈ range (j+1)) : MeasurableSet (U i) := by
    unfold U
    split
    · exact inspectTrial_measurable k hE
    · exact (inspectTrial_measurable k MeasurableSet.univ).compl
  have he : inspectFirst k j E = (↑(range (j+1)) : Set ℕ).pi U := by
    ext ω
    constructor
    · rintro ⟨hl,hr⟩ i hi
      have hh := Finset.mem_range.mp hi
      by_cases h : i = j
      · simpa [U,h] using hr
      · simpa [U,h] using hl i (by omega)
    · intro h
      constructor
      · intro i hi
        simpa [U,hi.ne] using h i (Finset.mem_range.mpr (by omega))
      · simpa [U] using h j (Finset.mem_range.mpr (by omega))
  rw [Measure.real, he, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod, prod_range_succ]
  have hu (i : ℕ) (hi : i ∈ range j) :
      ((μ.prod 𝓤) (U i)).toReal = 1 - ∫ d, inspectAccept k d ∂μ := by
    change (μ.prod 𝓤).real (U i) = _
    rw [show U i = (inspectTrial k univ)ᶜ from ite_eq_right (mem_range.mp hi).ne,
      probReal_compl_eq_one_sub (inspectTrial_measurable k MeasurableSet.univ),
      inspectTrial_prob μ k MeasurableSet.univ, setIntegral_univ]
  rw [prod_congr rfl hu, prod_const, card_range, show U j = inspectTrial k E from ite_eq_left rfl]
  exact congrArg (_ * ·) (inspectTrial_prob μ k hE)

include hI in
private theorem inspectCellLaw_probability : IsProbabilityMeasure (inspectCellLaw μ) := by
  have hs := inspectCell_weights μ hI
  constructor
  rw [inspectCellLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs.summable,
    hs.tsum_eq, ENNReal.ofReal_one]

include hI in
theorem inspectSource_probability : IsProbabilityMeasure (inspectSource μ) := by
  let : IsProbabilityMeasure (inspectCellLaw μ) := inspectCellLaw_probability μ hI
  unfold inspectSource
  infer_instance

include hI in
theorem inspectSource_mass (k j : ℕ) {E : Set Gap} (hE : MeasurableSet E) :
    (inspectSource μ).real ({k} ×ˢ inspectFirst k j E) = inspectMass μ k j E := by
  let : IsProbabilityMeasure (inspectCellLaw μ) := inspectCellLaw_probability μ hI
  have hk : (inspectCellLaw μ).real {k} = (inspectGapLaw μ).real (inspectCell k) := by
    rw [Measure.real, inspectCellLaw, Measure.sum_apply _ (measurableSet_singleton _),
      tsum_eq_single k (fun i hi => by simp [hi])]
    simp [ENNReal.toReal_ofReal measureReal_nonneg]
  rw [inspectSource, measureReal_prod_prod, hk, inspectFirst_prob μ k j hE, inspectMass, mul_assoc]

/-- A success on attempt j, with zero-based indexing. -/
def inspectHit (ω : ℕ × (Stream)) (j : ℕ) : Prop :=
  (ω.2 j).2 ≤ inspectAccept ω.1 (ω.2 j).1

/-- On the null event of infinite rejection use the first gap as a default. -/
def inspectSelected (ω : ℕ × (Stream)) : Gap := by
  classical
  exact if h : ∃ j, inspectHit ω j then (ω.2 (Nat.find h)).1 else (ω.2 0).1

private theorem inspect_event (E : Set Gap) :
    (⋃ p : ℕ × ℕ, {p.1} ×ˢ inspectFirst p.1 p.2 E) =
      {ω | (∃ j, inspectHit ω j) ∧ inspectSelected ω ∈ E} := by
  classical
  ext ω
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨k,j⟩,hk,hj⟩
    change ω.1 = k at hk
    subst k
    have hs : ∃ j, inspectHit ω j := ⟨j,hj.2.2⟩
    have hfirst : Nat.find hs = j := by
      refine le_antisymm (Nat.find_min' hs hj.2.2) (le_of_not_gt fun h => ?_)
      exact hj.1 _ h ⟨Set.mem_univ _,Nat.find_spec hs⟩
    exact ⟨hs, by rw [inspectSelected, dite_eq_left hs, hfirst]; exact hj.2.1⟩
  · rintro ⟨hs, he⟩
    rw [inspectSelected, dite_eq_left hs] at he
    exact ⟨(ω.1,Nat.find hs),rfl,fun i hi h => Nat.find_min hs hi h.2,he,Nat.find_spec hs⟩

private theorem inspect_disjoint (E : Set Gap) :
    Pairwise (fun p q : ℕ × ℕ =>
      Disjoint ({p.1} ×ˢ inspectFirst p.1 p.2 E) ({q.1} ×ˢ inspectFirst q.1 q.2 E)) := by
  rintro ⟨k,j⟩ ⟨l,i⟩ h
  refine disjoint_left.mpr ?_
  rintro ω ⟨hk,hj⟩ ⟨hl,hi⟩
  change ω.1 = k at hk
  change ω.1 = l at hl
  subst k l
  rcases lt_trichotomy j i with hji | hji | hji
  · exact hi.1 j hji ⟨mem_univ _, hj.2.2⟩
  · exact h (by rw [hji])
  · exact hj.1 i hji ⟨mem_univ _, hi.2.2⟩

private theorem inspect_event_measurable {E : Set Gap} (hE : MeasurableSet E) :
    MeasurableSet {ω | (∃ j, inspectHit ω j) ∧ inspectSelected ω ∈ E} := by
  rw [← inspect_event]
  exact MeasurableSet.iUnion fun p => (measurableSet_singleton _).prod
    (inspectFirst_measurable _ _ hE)

private theorem inspect_hit_measurable : MeasurableSet {ω | ∃ j, inspectHit ω j} := by
  simpa only [mem_univ, and_true] using inspect_event_measurable MeasurableSet.univ

theorem inspectSelected_measurable : Measurable inspectSelected := by
  classical
  intro E hE
  have he : inspectSelected ⁻¹' E =
      {ω | (∃ j, inspectHit ω j) ∧ inspectSelected ω ∈ E} ∪
      ({ω | ∃ j, inspectHit ω j}ᶜ ∩ {ω : ℕ × (Stream) | (ω.2 0).1 ∈ E}) := by
    ext ω
    by_cases h : ∃ j, inspectHit ω j
    · simp [h]
    · simp [h,inspectSelected]
  rw [he]
  exact (inspect_event_measurable hE).union (inspect_hit_measurable.compl.inter
    ((show Measurable (fun ω : ℕ × (Stream) => (ω.2 0).1) by fun_prop) hE))

include hI in
private theorem inspect_accepted (E : Set Gap) (hE : MeasurableSet E) :
    inspectSource μ {ω | (∃ j, inspectHit ω j) ∧ inspectSelected ω ∈ E} = inspectGapLaw μ E := by
  let : IsProbabilityMeasure (inspectSource μ) := inspectSource_probability μ hI
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  have h := hasSum_integral_iUnion (fun p : ℕ × ℕ =>
    (measurableSet_singleton p.1).prod (inspectFirst_measurable p.1 p.2 hE))
    (inspect_disjoint E) ((integrable_const (μ := inspectSource μ) (1:ℝ)).integrableOn)
  simp only [setIntegral_const, smul_eq_mul, mul_one, inspectSource_mass μ hI _ _ hE,
    inspect_event] at h
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h.unique (inspect_joint μ hI hE))

include hI in
/-- The actual independent stream succeeds after finitely many inspections. -/
theorem inspect_ae_hit : ∀ᵐ ω ∂inspectSource μ, ∃ j, inspectHit ω j := by
  let : IsProbabilityMeasure (inspectSource μ) := inspectSource_probability μ hI
  let : IsProbabilityMeasure (inspectGapLaw μ) := inspectGapLaw_probability μ hI
  apply (mem_ae_iff_prob_eq_one inspect_hit_measurable).mpr
  simpa only [mem_univ, and_true, measure_univ] using inspect_accepted μ hI univ MeasurableSet.univ

include hI in
/-- The first accepted gap has exactly the reciprocal density law. -/
theorem inspectSelected_law : (inspectSource μ).map inspectSelected = inspectGapLaw μ := by
  ext E hE
  rw [Measure.map_apply inspectSelected_measurable hE, ← inspect_accepted μ hI E hE]
  apply measure_congr
  filter_upwards [inspect_ae_hit μ hI] with ω h
  simp [h]

end ThresholdHC.SharpConstants
end
