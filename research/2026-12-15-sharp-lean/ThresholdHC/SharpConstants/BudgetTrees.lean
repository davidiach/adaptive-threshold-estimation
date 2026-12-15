import ThresholdHC.SharpConstants.CompletedAverages
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.ReadTrees

/-!
# The one-call binary tape law

A gap and one independent uniform variable select the hidden sign.
A fresh iid uniform stream then generates the successive flips on that
coin. Only the resulting binary tape is used by the stopping rule.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap)

local notation "Tape" => ℕ → Bool
local notation "𝓤" => (volume.restrict (Set.Ioc (0 : ℝ) 1))

private theorem budget_unit_probability : IsProbabilityMeasure 𝓤 :=
  ⟨by simp⟩

private theorem budget_unit_cdf {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (𝓤).real (Set.Iic p) = p := by
  rw [measureReal_restrict_apply measurableSet_Iic]
  have h : Set.Iic p ∩ Set.Ioc 0 1 = Set.Ioc 0 p := by
    ext x
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hp.2⟩⟩
  rw [h, Real.volume_real_Ioc_of_le hp.1, sub_zero]

attribute [local instance] budget_unit_probability

private theorem budget_bernoulli_word
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) (u : Tape) :
    let a := ∑ j ∈ range k, if u j then 1 else 0
    (Measure.infinitePi (fun _ : ℕ => 𝓤)).real
      {x | ∀ j < k, (if x j ≤ p then true else false) = u j} = p ^ (a : ℕ) * (1-p) ^ (k-a) := by
  intro a
  let S := fun j => if u j then Set.Iic p else (Set.Iic p)ᶜ
  have hm (j) (_ : j ∈ range k) : MeasurableSet (S j) := by
    unfold S
    split <;> measurability
  have he : {x : ℕ → ℝ | ∀ j < k, (if x j ≤ p then true else false) = u j} =
      (↑(range k) : Set ℕ).pi S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_coe, mem_range]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    cases h : u j <;> simp [S, h]
  rw [Measure.real, he, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod]
  have hv (j : ℕ) (_ : j ∈ range k) : (𝓤 (S j)).toReal = if u j then p else 1-p := by
    change (𝓤).real (S j) = _
    unfold S
    split
    · exact budget_unit_cdf hp
    · rw [probReal_compl_eq_one_sub measurableSet_Iic, budget_unit_cdf hp]
  rw [prod_congr rfl hv, prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := range k) (fun j => u j = true)
  rw [card_range] at h
  simp only [a, sum_boole, Nat.cast_id]
  rw [show k - ((range k).filter (fun j => u j = true)).card =
    ((range k).filter (fun j => ¬u j = true)).card by omega]

private theorem budget_prod_real {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure A} {Q : Measure B} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set (A × B)} (hs : MeasurableSet s) :
    (P.prod Q).real s = ∫ x, Q.real (Prod.mk x ⁻¹' s) ∂P := by
  rw [← integral_indicator_one hs, integral_prod _ (show Integrable (s.indicator (1 : A × B → ℝ)) (P.prod Q) from
    (integrable_const (1 : ℝ)).indicator hs)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← integral_indicator_one (measurable_prodMk_left hs)]
  rfl

/-- Law of the observable flip stream, including the unknown sign mixture. -/
def binaryTapeLaw (μ : Measure Gap) (f : Gap → ℝ) : Measure (Tape) :=
  (μ.prod ((𝓤).prod (Measure.infinitePi (fun _ : ℕ => 𝓤)))).map
    (fun z j => if z.2.2 j ≤ (if z.2.1 ≤ f z.1 then 1/2 + z.1.val else 1/2 - z.1.val)
      then true else false)

private theorem measurable_binary_tape {f : Gap → ℝ} (hf : Measurable f) :
    Measurable (fun (z : Gap × ℝ × (ℕ → ℝ)) (j : ℕ) =>
      if z.2.2 j ≤ (if z.2.1 ≤ f z.1 then 1/2 + z.1.val else 1/2 - z.1.val)
        then true else false) := by
  have h : Measurable (fun z : Gap × ℝ × (ℕ → ℝ) =>
      if z.2.1 ≤ f z.1 then 1/2 + z.1.val else 1/2 - z.1.val) :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  exact Measurable.of_eval fun j => Measurable.ite
    (measurableSet_le ((measurable_pi_apply j).comp (by fun_prop)) h) measurable_const measurable_const

theorem binaryTapeLaw_probability (μ : Measure Gap) [IsProbabilityMeasure μ]
    {f : Gap → ℝ} (hf : Measurable f) : IsProbabilityMeasure (binaryTapeLaw μ f) := by
  constructor
  unfold binaryTapeLaw
  rw [Measure.map_apply (measurable_binary_tape hf) MeasurableSet.univ]
  simp

/-- Each prefix has exactly the word probability used in the finite
adaptive experiment, including prefixes of probability zero. -/
theorem binaryTapeLaw_word (μ : Measure Gap) [IsProbabilityMeasure μ]
    {f : Gap → ℝ} (hf : Measurable f) (hv : ∀ d, f d ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (u : Tape) :
    (binaryTapeLaw μ f).real {x | ∀ j < k, x j = u j} =
      wordLaw μ f k (∑ j ∈ range k, if u j then 1 else 0) := by
  have hm : MeasurableSet {x : Tape | ∀ j < k, x j = u j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j) (measurableSet_singleton _)
  let a : ℕ := ∑ j ∈ range k, if u j then 1 else 0
  let F := fun p : ℝ => p ^ a * (1-p) ^ (k-a)
  unfold binaryTapeLaw wordLaw
  rw [map_measureReal_apply (measurable_binary_tape hf) hm,
    budget_prod_real ((measurable_binary_tape hf) hm)]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only
  rw [budget_prod_real (measurable_prodMk_left ((measurable_binary_tape hf) hm))]
  have hd := d.property
  have hp : 1/2 + d.val ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hn : 1/2 - d.val ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  let Y := (Set.Iic (f d)).piecewise (fun _ => F (1/2 + d.val)) (fun _ => F (1/2 - d.val))
  trans ∫ y, Y y ∂𝓤
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change (Measure.infinitePi (fun _ : ℕ => 𝓤)).real
      {x | ∀ j < k, (if x j ≤ (if y ≤ f d then 1/2 + d.val else 1/2 - d.val)
        then true else false) = u j} = Y y
    by_cases h : y ≤ f d
    · simp only [Y, Set.piecewise, Set.mem_Iic, h, ite_true]
      exact budget_bernoulli_word hp k u
    · simp only [Y, Set.piecewise, Set.mem_Iic, h, ite_false]
      exact budget_bernoulli_word hn k u
  · unfold Y
    rw [integral_piecewise measurableSet_Iic (integrable_const _) (integrable_const _),
      setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub measurableSet_Iic,
      budget_unit_cdf (hv d), smul_eq_mul, smul_eq_mul]
    simp only [F, a, show 1 - (1/2 + d.val) = 1/2 - d.val by ring,
      show 1 - (1/2 - d.val) = 1/2 + d.val by ring]

end ThresholdHC.SharpConstants
end

/-!
# Restrict independent seed and tape pairs to a fixed seed vector

Each scheduler leaf specifies a finite cylinder of binary prefixes.
Intersecting with the chosen seeds leaves a product rectangle in each
of the first b coordinates, so the measure factors before summing leaves.
-/

noncomputable section

namespace ThresholdHC.SharpConstants
open Finset MeasureTheory

theorem seed_prob_sum {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ] (b : ℕ) :
    (∑ s : Fin b → S, ∏ i, σ.real {s i}) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin b) (x : S) => σ.real {x})]
  simp

theorem seed_restrict_mass {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ] (P : Measure (ℕ → Bool)) [IsProbabilityMeasure P]
    {b : ℕ} (s : Fin b → S) (n : Fin b → ℕ) (v : ℕ → ℕ → Bool) :
    let ν := Measure.infinitePi (fun _ : ℕ => σ.prod P)
    let E := {ω : ℕ → S × (ℕ → Bool) | ∀ i : Fin b, (ω i).1 = s i}
    ((ν.restrict E).map (fun ω i => (ω i).2)).real (readCell n v) =
      (∏ i, σ.real {s i}) * (Measure.infinitePi (fun _ : ℕ => P)).real (readCell n v) := by
  intro ν E
  let T (ω : ℕ → S × (ℕ → Bool)) (i : ℕ) := (ω i).2
  have ht : Measurable T := by unfold T; fun_prop
  let a := fun i : ℕ => if h : i < b then n ⟨i,h⟩ else 0
  let U := fun i : ℕ => {x : ℕ → Bool | ∀ j < a i, x j = v i j}
  let R := fun i : ℕ => if h : i < b then ({s ⟨i,h⟩} : Set S) else Set.univ
  have hm (i : ℕ) (_ : i ∈ range b) : MeasurableSet (U i) := by
    simp only [U, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j) (measurableSet_singleton _)
  have hr (i : ℕ) (hi : i ∈ range b) : MeasurableSet (R i ×ˢ U i) := by
    apply MeasurableSet.prod _ (hm i hi)
    simp only [R, dite_eq_left (mem_range.mp hi)]
    exact measurableSet_singleton _
  have he : readCell n v = (↑(range b) : Set ℕ).pi U := by
    ext ω
    constructor
    · intro h i hi
      have hh := mem_range.mp hi
      simpa only [U, Set.mem_ofPred_eq, a, dite_eq_left hh] using h ⟨i,hh⟩
    · intro h i
      simpa only [U, Set.mem_ofPred_eq, a, dite_eq_left i.isLt] using
        h i (mem_range.mpr i.isLt)
  have hf : T ⁻¹' readCell n v ∩ E =
      (↑(range b) : Set ℕ).pi (fun i => R i ×ˢ U i) := by
    rw [he]
    ext ω
    constructor
    · rintro ⟨h,h'⟩ i hi
      refine ⟨?_, h i hi⟩
      have hh := mem_range.mp hi
      simpa only [R, dite_eq_left hh, Set.mem_singleton_iff] using h' ⟨i,hh⟩
    · intro h
      refine ⟨fun i hi => (h i hi).2, ?_⟩
      intro i
      simpa only [R, dite_eq_left i.isLt, Set.mem_singleton_iff] using
        (h i (mem_range.mpr i.isLt)).1
  change ((ν.restrict E).map T).real _ = _
  unfold ν
  rw [Measure.real, Measure.map_apply ht (readCell_measurable n v),
    Measure.restrict_apply ((readCell_measurable n v).preimage ht), hf,
    Measure.infinitePi_pi _ hr, ENNReal.toReal_prod]
  conv_rhs =>
    rhs
    rw [Measure.real, he, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod]
  rw [← Fin.prod_univ_eq_prod_range, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simp only [Measure.prod_prod, ENNReal.toReal_mul, R, dite_eq_left i.isLt, Measure.real]

end ThresholdHC.SharpConstants
end

/-! # The finite hard-budget minimax risk and the completed estimator -/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Finset
open ThresholdHC.Tier6 (Gap signMean)

local notation "Tape" => ℕ → Bool
variable (μ : Measure Gap)

/-- All squared-error bounds realized by finite randomized adaptive
trees obeying a flip bound on every leaf, including null leaves. -/
def hardTreeRiskSet (B : ℝ) : Set ℝ :=
  {R | 0 ≤ R ∧
    ∃ (m l : ℕ) (q X : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ),
      SamplingTree q N K b 1 0 0 univ ∧ (∀ w, (∑ i, (N w i : ℝ)) ≤ B) ∧
      ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
        let P := fun w => q w * ∏ j, wordLaw μ f (N w j) (K w j)
        (∑ w, P w * (X w - signMean μ f)^2) ≤ R}

/-- Hard-budget RMS over all finite randomized sampling trees. -/
def hardTreeMinimax (B : ℝ) : ℝ := √(sInf (hardTreeRiskSet μ B))

variable [IsProbabilityMeasure μ] {B : ℝ}

theorem hardTreeRiskSet_quarter (hB : 0 ≤ B) : 1 / 4 ∈ hardTreeRiskSet μ B := by
  refine ⟨by norm_num, 1, 0, fun _ => 1, fun _ => 1/2, 0, 0, 0, ?_, ?_, ?_⟩
  · rw [show (univ : Finset (Fin 1)) = {0} by ext i; simp]
    exact SamplingTree.stop _ _
  · intro w
    simpa
  · intro f hf hv P
    obtain ⟨h0, h1⟩ := signMean_mem μ hf hv
    simp only [P, Fintype.prod_empty, one_mul, Fin.sum_univ_one]
    nlinarith

theorem hardTreeRiskSet_subset_finiteTreeRiskSet (B : ℝ) :
    hardTreeRiskSet μ B ⊆ finiteTreeRiskSet μ B := by
  rintro R ⟨hr, m, l, q, X, N, K, b, tree, hw, hx⟩
  refine ⟨hr, m, l, q, X, N, K, b, tree, ?_⟩
  intro f hf hv P
  obtain ⟨hroot, hn, hadd⟩ := wordLaw_valid μ hf hv
  have he : (∑ w, P w) = 1 := tree.normalized _ hroot hadd
  have hp (w) : 0 ≤ P w := mul_nonneg (tree.seed_nonneg zero_le_one _ (mem_univ w))
    (prod_nonneg fun _ _ => hn _ _)
  refine ⟨(sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hw w) (hp w))).trans ?_,
    hx _ hf hv⟩
  rw [← sum_mul, he, one_mul]

theorem finiteTreeMinimax_le_hardTreeMinimax (hB : 0 ≤ B) :
    finiteTreeMinimax μ B ≤ hardTreeMinimax μ B :=
  Real.sqrt_le_sqrt (csInf_le_csInf (finiteTreeRiskSet_bddBelow μ B)
    ⟨_, hardTreeRiskSet_quarter μ hB⟩ (hardTreeRiskSet_subset_finiteTreeRiskSet μ B))

omit [IsProbabilityMeasure μ] in
theorem hardTreeMinimax_sq_le {R : ℝ} (hR : R ∈ hardTreeRiskSet μ B) :
    (hardTreeMinimax μ B)^2 ≤ R := by
  have h : 0 ≤ sInf (hardTreeRiskSet μ B) := le_csInf ⟨_, hR⟩ (fun _ hr => hr.1)
  rw [hardTreeMinimax, Real.sq_sqrt h]
  exact csInf_le ⟨0, fun _ hr => hr.1⟩ hR

/-- A single completed-average tree, independent of the unknown sign
law, realizes any uniform bound computed in the iid tape model. The
post-processing g can be any real function, in particular shift and clip. -/
theorem completed_hard_tree_risk (C : (Tape) → ℕ) (Z : (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ x y, (∀ j < C x, x j = y j) → C y = C x ∧ Z y = Z x)
    {b : ℕ} (hb : (b : ℝ) ≤ B) (g : ℝ → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f : Gap → ℝ, ∀ hf : Measurable f, (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      let _ := binaryTapeLaw_probability μ hf
      let K := completedCount (fun x => (C x : ℝ)) b
      let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
      (∫ ω, (g (avg ω) - signMean μ f)^2
        ∂Measure.infinitePi (fun _ : ℕ => binaryTapeLaw μ f)) ≤ R) :
    R ∈ hardTreeRiskSet μ B := by
  obtain ⟨m, N, K, X, t, hn, ht⟩ := completed_sampling_tree C Z hc hp b
  refine ⟨hr, m, b, 1, g ∘ X, N, K, fun _ => b, t, ?_, ?_⟩
  · intro w
    rw [← Nat.cast_sum, hn]
    exact hb
  · intro f hf hv P
    let _ := binaryTapeLaw_probability μ hf
    have hh := ht _ _ (binaryTapeLaw_word μ hf hv) (fun x => (g x - signMean μ f)^2)
    simp only [P, Pi.one_apply, one_mul, Function.comp_apply]
    exact hh.symm.trans_le (h f hf hv)

/-- Direct one-call moment criterion for an upper bound on the actual
hard-tree minimax risk. It contains no assumption on a budgeted procedure. -/
theorem hardTreeMinimax_of_call (C : (Tape) → ℕ) (Z : (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ x y, (∀ j < C x, x j = y j) → C y = C x ∧ Z y = Z x)
    (hm : Measurable C) (hZ : Measurable Z)
    {b : ℕ} (hb : (b : ℝ) ≤ B) (hb' : 0 < b)
    {N η : ℝ} (hN : ∀ x, (C x : ℝ) ≤ N) (hn : 4 * N ≤ b) (hη : η < 1 / 4)
    {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      let P := binaryTapeLaw μ f
      let m := ∫ x, Z x ∂P
      let v := ProbabilityTheory.variance Z P
      let c := ∫ x, (C x : ℝ) ∂P
      let p := P.real {x | η * b < C x}
      MemLp Z 2 P ∧ v * c / (1 - 2 * η) +
        2 * c * (∫ x, (if η * b < C x then (Z x - m)^2 else 0) ∂P) +
        2 * p * v * (b + N) + b * (m + 1/2 - signMean μ f)^2 ≤ b * R) :
    (hardTreeMinimax μ B)^2 ≤ R := by
  apply hardTreeMinimax_sq_le
  refine completed_hard_tree_risk μ C Z hc hp hb (fun z => max 0 (min 1 (z + 1/2))) hr ?_
  intro f hf hv
  let _ := binaryTapeLaw_probability μ hf
  have hcall := h f hf hv
  have he := completed_clipped_mse (C := fun x => (C x : ℝ)) (fun x => by exact_mod_cast hc x)
    hN hn hη (by fun_prop) hZ hcall.1 (signMean_mem μ hf hv)
  exact le_of_mul_le_mul_left (he.trans hcall.2) (by positivity)

end ThresholdHC.SharpConstants
end
