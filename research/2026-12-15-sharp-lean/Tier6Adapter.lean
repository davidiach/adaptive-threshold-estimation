import ThresholdHC.SharpConstants.BridgePrefixes
import ThresholdHC.Tier6.Full

/-!
# Historical adaptive estimators satisfy the observed-prefix law

A bounded indicator test of the actual Tier 6 experiment determines the
probability of each observed word jointly with an arbitrary seed event.
The likelihood factors over exactly the labels queried along that word.
This transfers the observed-prefix minimax lower bound to the historical
minimax risk for every gap probability law and budget.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open MeasureTheory Finset
open scoped ENNReal
open ThresholdHC.Proofs ThresholdHC.Tier3 ThresholdHC.Tier4 ThresholdHC.Tier5 ThresholdHC.Tier6

variable {n : ℕ}

private theorem counted_likelihood (a : Fin n → ℕ) (w : Fin n → Bool) (j : ℕ) (x : ℝ) :
    (∏ i, if a i = j then obsProb x (some (w i)) else 1) =
      x ^ (∑ i, if a i = j ∧ w i = true then 1 else 0 : ℕ) *
      (1-x) ^ ((∑ i, if a i = j then 1 else 0 : ℕ) -
        (∑ i, if a i = j ∧ w i = true then 1 else 0 : ℕ)) := by
  let N := fun i => if a i = j then 1 else 0
  let H := fun i => if a i = j ∧ w i = true then 1 else 0
  let T := fun i => if a i = j ∧ w i = false then 1 else 0
  have he : ∑ i, N i = (∑ i, T i) + ∑ i, H i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : a i = j <;> cases b : w i <;> simp [N,H,T,h,b]
  change _ = x ^ (∑ i, H i) * (1-x) ^ ((∑ i, N i) - ∑ i, H i)
  rw [he,Nat.add_sub_cancel,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : a i = j <;> cases b : w i <;> simp [obsProb,H,T,h,b]

private theorem histBefore_some (w : Fin n → Bool) (i : Fin n) :
    histBefore (some ∘ w) i = hist w i := by
  let u := fun j : Fin i.val => w (Fin.castLE i.isLt.le j)
  change (List.ofFn (some ∘ u)).filterMap id = List.ofFn u
  rw [← List.map_ofFn]
  simp [List.filterMap_map]

/-- At every nonstopped binary prefix the creation law is exactly the
sign-mixture likelihood of the actually visited labels. -/
theorem creationLaw_eq_hiddenLikelihood (p : Policy) (w : Fin n → Bool)
    (hp : ∀ i, p (hist w i) ≠ none) (f : Gap → ℝ) (g : ℕ → Gap) :
    creationLaw p (fun j => (g j : ℝ)) (fun j => f (g j)) (some ∘ w) =
      hiddenLikelihood f p w g := by
  let v : Prefix n := some ∘ w
  let a := fun i => (p (hist w i)).getD 0
  let m := coinCap n p
  let c := capPolicy m p
  have ha (i) : p (histBefore v i) = some (a i) := by
    dsimp only [v]
    rw [histBefore_some w i]
    have hn := hp i
    unfold a
    cases e : p (hist w i)
    · contradiction
    · rfl
  have hlt (i) : a i < m := selected_lt_coinCap p v i _ (ha i)
  have hc (i) : c (histBefore v i) = some ⟨a i,hlt i⟩ := by
    simp [c,capPolicy,ha i,hlt i]
  have hv : pathValidity c v = 1 := by
    unfold pathValidity
    exact prod_eq_one fun i _ => by simp [hc i]
  let N := fun j => ∑ i, if a i = j then 1 else 0
  let K := fun j => ∑ i, if a i = j ∧ w i = true then 1 else 0
  have hlike (j : Fin m) (x : ℝ) :
      coinLike c v j x = x ^ K j.val * (1-x) ^ (N j.val - K j.val) := by
    refine Eq.trans ?_ (counted_likelihood a w j.val x)
    unfold coinLike
    apply prod_congr rfl
    intro i _
    have he : c (histBefore v i) = some j ↔ a i = j.val := by
      rw [hc i,Option.some.injEq,Fin.ext_iff]
    exact ite_cond_congr (propext he)
  let L := fun j => mixture f (N j) (K j) (g j)
  have hs : univ.image a ⊆ univ.image (Fin.val : Fin m → ℕ) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_image.mpr ⟨⟨a i,hlt i⟩,mem_univ _,rfl⟩
  have hone (j) (_ : j ∈ univ.image (Fin.val : Fin m → ℕ)) (hj : j ∉ univ.image a) :
      L j = 1 := by
    have hne (i) : a i ≠ j := fun e => hj (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [L,N,K,hne,mixture]
  have hprod := prod_subset hs hone
  rw [prod_image Fin.val_injective.injOn] at hprod
  refine Eq.trans ?_ hprod.symm
  rw [creationLaw,transcriptLaw_factor,hv,one_mul]
  apply prod_congr rfl
  intro j _
  rw [hlike,hlike]
  have h₀ : 1 - (1/2+(g j.val:ℝ)) = 1/2-(g j.val:ℝ) := by ring
  have h₁ : 1 - (1/2-(g j.val:ℝ)) = 1/2+(g j.val:ℝ) := by ring
  rw [h₀,h₁]
  rfl

variable {R : Type} [MeasurableSpace R] (μ : Measure Gap) [IsProbabilityMeasure μ]
  (A : AdaptiveEstimator R)

private theorem measurable_tape_entry (i : ℕ) (o : Option Bool) :
    MeasurableSet {z : PopulationSeed R × ProcessTape | z.2 i = o} := by
  have hm : Measurable (fun z : PopulationSeed R × ProcessTape => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact hm (measurableSet_singleton o)

/-- Evaluate the actual Tier 6 experiment on one seed event and one binary
word. The cap in the historical construction can vary with the seed. -/
theorem experimentLaw_cell (q : SignLaw) (w : Fin n → Bool)
    {D : Set R} (hD : MeasurableSet D)
    (hp : ∀ r ∈ D, ∀ i, A.policy r (hist w i) ≠ none) :
    (experimentLaw μ A q).real (cell (fun z => z.1.1) Prod.snd D w) =
      ∫ r in D, (∫ g, hiddenLikelihood q.val (A.policy r) w g
        ∂Measure.infinitePi (fun _ : ℕ => μ)) ∂A.randomLaw := by
  classical
  let v : Prefix n := some ∘ w
  let U : Set (PopulationSeed R) := D ×ˢ Set.univ
  let E : Set (PopulationSeed R × ProcessTape) := cell (fun z => z.1.1) Prod.snd D w
  have hU : MeasurableSet U := hD.prod MeasurableSet.univ
  have hE : MeasurableSet E := by
    have hs : MeasurableSet {z : PopulationSeed R × ProcessTape | Seen w z.2} := by
      simp only [Seen,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurable_tape_entry _ _
    exact ((measurable_fst.comp measurable_fst) hD).inter hs
  let test : PopulationSeed R → Prefix n → ℝ :=
    fun u y => if y = v then (if u ∈ U then 1 else 0) else 0
  have hm (y) : Measurable (fun u => test u y) := by
    by_cases h : y = v
    · simp only [test,h,↓reduceIte]
      exact measurable_const.ite hU measurable_const
    · simpa only [test,h,↓reduceIte] using
        (measurable_const : Measurable (fun _ : PopulationSeed R => (0 : ℝ)))
  have hb : ∃ C : ℝ, ∀ u y, |test u y| ≤ C := by
    refine ⟨1,fun u y => ?_⟩
    unfold test
    split_ifs <;> norm_num
  have hleft : (fun z : PopulationSeed R × ProcessTape =>
      test z.1 (processPrefix n z.2)) = E.indicator 1 := by
    funext z
    have he : processPrefix n z.2 = v ↔ Seen w z.2 := funext_iff
    by_cases h : Seen w z.2 <;> simp [test,Set.indicator,he,h,E,cell,U]
  let L : PopulationSeed R → ℝ := fun u =>
    creationLaw (populationPolicy A u) (populationGap u) (populationPrior q u) v
  have hsum (u : PopulationSeed R) :
      (∑ y, creationLaw (populationPolicy A u) (populationGap u) (populationPrior q u) y *
        test u y) = U.indicator L u := by
    rw [sum_eq_single v]
    · by_cases h : u ∈ U <;> simp [test,L,Set.indicator,h]
    · intro y _ h
      simp [test,h]
    · simp
  have hreal := (population_realization R μ A q).2 n test hm hb
  rw [hleft,integral_indicator_one hE] at hreal
  simp_rw [hsum] at hreal
  rw [integral_indicator hU] at hreal
  have hmL : Measurable L :=
    measurable_creationLaw (populationPolicy A) (measurable_populationPolicy A)
      populationGap (populationPrior q) measurable_populationGap (measurable_populationPrior q) v
  have hi : Integrable L (populationSeedLaw μ A) := by
    apply (integrable_const (1 : ℝ)).mono' hmL.aestronglyMeasurable
    filter_upwards [] with u
    have h := creationLaw_total n (populationPolicy A u) (populationGap u) (populationPrior q u)
      (populationGap_range u) (populationPrior_range q u)
    have h₀ : 0 ≤ L u := h.1 v
    rw [Real.norm_eq_abs,abs_of_nonneg h₀]
    exact (single_le_sum (fun y _ => h.1 y) (mem_univ v)).trans_eq h.2
  refine hreal.trans ?_
  unfold populationSeedLaw at hi ⊢
  unfold U
  rw [setIntegral_prod L hi.integrableOn]
  refine setIntegral_congr_fun hD fun r hr => ?_
  rw [setIntegral_univ]
  exact integral_congr_ae (ae_of_all _ fun g =>
    creationLaw_eq_hiddenLikelihood (A.policy r) w (hp r hr) q.val g)

/-- Extend the experiment by the zero measure off the space of sign laws.
All comparison statements use it only at measurable probability kernels. -/
def tier6Law (f : Gap → ℝ) : Measure (PopulationSeed R × ProcessTape) := by
  classical
  exact if h : Valid f then experimentLaw μ A ⟨f,h⟩ else 0

theorem tier6Law_eq {f : Gap → ℝ} (h : Valid f) :
    tier6Law μ A f = experimentLaw μ A ⟨f,h⟩ := by
  rw [tier6Law,dite_eq_left h]

theorem tier6_realizes : Realizes μ A.randomLaw (tier6Law μ A) A.policy
    (fun z => z.1.1) Prod.snd := by
  refine ⟨?_,A.policy_measurable,measurable_fst.comp measurable_fst,measurable_snd,?_,?_⟩
  · intro f hf
    rw [tier6Law_eq μ A hf]
    infer_instance
  · intro f hf
    rw [tier6Law_eq μ A hf]
    let q : SignLaw := ⟨f,hf⟩
    exact ae_all_iff.mpr (fun n =>
      realized_creation_valid_step (populationSeedLaw μ A) (experimentLaw μ A q) Prod.fst Prod.snd
        (populationPolicy A) populationGap (populationPrior q) measurable_fst
        measurable_tape_entry (measurable_populationPolicy A)
        (population_realization R μ A q).2 n)
  · intro n w D hD hp f hf
    rw [tier6Law_eq μ A hf]
    exact experimentLaw_cell μ A ⟨f,hf⟩ w hD hp

theorem total_eq_totalProcessWork (t : ProcessTape) : total t = totalProcessWork t := rfl

/-- The expected-work hypothesis alone gives an observed-prefix
representation of every historical adaptive estimator. -/
theorem tier6_hasAdaptivePrefixes {B : ℝ} (hw : UniformBudget μ A B) :
    HasAdaptivePrefixes μ (tier6Law μ A) (fun z => duration z.2) (populationOutput A) := by
  refine (tier6_realizes μ A).hasAdaptivePrefixes A.output A.output_measurable ?_
  intro f hf
  rw [tier6Law_eq μ A hf]
  have hfin : (∫⁻ z, total z.2 ∂experimentLaw μ A ⟨f,hf⟩) < ∞ :=
    lt_of_le_of_lt (hw ⟨f,hf⟩) ENNReal.ofReal_lt_top
  exact (ae_lt_top (measurable_total.comp measurable_snd) hfin.ne).mono fun _ hz => hz.ne

theorem worstRMS_eq_maximalRMSRisk :
    worstRMS μ (tier6Law μ A) (populationOutput A) = maximalRMSRisk μ A := by
  unfold worstRMS maximalRMSRisk
  apply iSup_congr
  intro f
  rw [tier6Law_eq μ A f.property]
  rfl

theorem prefixMinimax_le_maximalRMSRisk {B : ℝ} (hw : UniformBudget μ A B) :
    ENNReal.ofReal (prefixMinimax μ B) ≤ maximalRMSRisk μ A := by
  rw [← worstRMS_eq_maximalRMSRisk μ A]
  refine (tier6_realizes μ A).prefixMinimax_le A.output A.output_measurable ?_
  intro f hf
  rw [tier6Law_eq μ A hf]
  exact hw ⟨f,hf⟩

/-- All prefix-model minimax lower bounds carry over to the full Tier 6
adaptive-estimation problem with no loss in the constant. -/
theorem prefixMinimax_le_minimaxRisk (B : ℝ) :
    ENNReal.ofReal (prefixMinimax μ B) ≤ minimaxRisk μ B := by
  unfold minimaxRisk
  refine le_sInf ?_
  rintro r ⟨R,inst,A,hw,rfl⟩
  exact prefixMinimax_le_maximalRMSRisk μ A hw

end ThresholdHC.SharpConstants.Bridge
end
