import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import ThresholdHC.SharpConstants.Attainment
import ThresholdHC.SharpConstants.CompletedAverages
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Mixtures

/-! The completed estimator on any iid sample space depends on the
one-call law only through the joint distribution of cost and score. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset

def completedLoss (b : ℕ) (θ : ℝ) (ω : ℕ → ℕ × ℝ) : ℝ :=
  let k := completedCount (fun x : ℕ × ℝ => (x.1:ℝ)) b ω
  let m := (∑ i ∈ range k, (ω i).2) / (k:ℝ)
  (max 0 (min 1 (m + 1/2)) - θ)^2

theorem measurable_completedLoss (b : ℕ) (θ : ℝ) : Measurable (completedLoss b θ) := by
  let K := completedCount (fun x : ℕ × ℝ => (x.1:ℝ)) b
  have hk : Measurable K := by
    unfold K completedCount
    apply measurable_findGreatest
    intro k _
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (show Measurable (fun ω : ℕ → ℕ × ℝ => (ω i).1) by fun_prop)
  have hf : Measurable (fun z : ℕ × (ℕ → ℕ × ℝ) =>
      (∑ i ∈ range z.1, (z.2 i).2) / (z.1:ℝ)) := by
    apply measurable_from_prod_countable_right
    intro k
    change Measurable (fun ω : ℕ → ℕ × ℝ => (∑ i ∈ range k, (ω i).2) / (k:ℝ))
    fun_prop
  exact ((measurable_const.max (measurable_const.min
    ((hf.comp (hk.prodMk measurable_id)).add_const _))).sub_const _).pow_const _

theorem completedLoss_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : α → ℕ × ℝ) (g : β → ℕ × ℝ) (hf : Measurable f) (hg : Measurable g)
    (he : P.map f = Q.map g) (b : ℕ) (θ : ℝ) :
    (∫ ω, completedLoss b θ (fun i => f (ω i)) ∂Measure.infinitePi (fun _ : ℕ => P)) =
    ∫ ω, completedLoss b θ (fun i => g (ω i)) ∂Measure.infinitePi (fun _ : ℕ => Q) := by
  rw [← integral_map (show Measurable (fun ω : ℕ → α => fun i => f (ω i)) by
    fun_prop).aemeasurable (measurable_completedLoss b θ).aestronglyMeasurable,
    ← integral_map (show Measurable (fun ω : ℕ → β => fun i => g (ω i)) by
    fun_prop).aemeasurable (measurable_completedLoss b θ).aestronglyMeasurable,
    Measure.infinitePi_map_pi _ (f := fun _ => f) (fun _ => hf),
    Measure.infinitePi_map_pi _ (f := fun _ => g) (fun _ => hg), he]

theorem joint_law_of_bounded_integrals {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : α → ℕ × ℝ) (g : β → ℕ × ℝ) (hf : Measurable f) (hg : Measurable g)
    (he : ∀ F : ℕ × ℝ → ℝ, (∃ M, ∀ x, |F x| ≤ M) →
      (∫ x, F (f x) ∂P) = ∫ y, F (g y) ∂Q) : P.map f = Q.map g := by
  ext s hs
  rw [Measure.map_apply hf hs,Measure.map_apply hg hs,← ofReal_measureReal (μ := P),
    ← ofReal_measureReal (μ := Q),← integral_indicator_one (hf hs),← integral_indicator_one (hg hs)]
  apply congrArg ENNReal.ofReal
  have h := he (s.indicator (fun _ => (1:ℝ))) ⟨1,fun x => by
    by_cases hx : x ∈ s <;> simp [hx]⟩
  convert h using 2
  · funext x; by_cases hx : f x ∈ s <;> simp [hx]
  · funext y; by_cases hy : g y ∈ s <;> simp [hy]

end ThresholdHC.SharpConstants
end

/-! The two orientations of the count-state stopping rule as a single
probability law on a countable sample space. Coins are charged at least
one flip even at states of depth zero, which have zero probability. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

abbrev CountCall := (ℕ × ℕ) × Bool

def countDuration (x : CountCall) : ℕ := max 1 x.1.1

def countScore (Z : ℕ × ℕ → ℝ) (x : CountCall) : ℝ := if x.2 then Z x.1 else -Z x.1

def branchLaw (w : ℕ × ℕ → ℝ) (b : Bool) : Measure CountCall :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (i,b)

def countCallLaw (μ : Measure Gap) (A : ℕ × ℕ → ℝ) (q : Gap → ℝ) : Measure CountCall :=
  branchLaw (orientedMass μ q A) true + branchLaw (orientedMass μ (fun d => 1-q d) A) false

theorem branchLaw_mass {w : ℕ × ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : HasSum w (1/2))
    (b : Bool) : branchLaw w b Set.univ = ENNReal.ofReal (1/2) := by
  simp only [branchLaw,Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ,Set.indicator_univ,Pi.one_apply,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hs.summable,hs.tsum_eq]

theorem branchLaw_integral {w : ℕ × ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {b : Bool} {f : CountCall → ℝ} (hf : Integrable f (branchLaw w b)) :
    HasSum (fun i => f (i,b) * w i) (∫ x, f x ∂branchLaw w b) := by
  have H := hasSum_integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)
    ((integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)).mp hf)
  simpa only [branchLaw,smul_eq_mul,ENNReal.toReal_ofReal (hw _),mul_comm] using H

theorem paired_integral {l r : ℕ × ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    {f : CountCall → ℝ} (hf : Integrable f (branchLaw l true + branchLaw r false))
    {m : ℝ} (hs : HasSum (fun i => f (i,true) * l i + f (i,false) * r i) m) :
    (∫ x, f x ∂(branchLaw l true + branchLaw r false)) = m := by
  obtain ⟨hl',hr'⟩ := integrable_add_measure.mp hf
  rw [integral_add_measure hl' hr']
  exact ((branchLaw_integral hl hl').add (branchLaw_integral hr hr')).unique hs

theorem paired_nonneg_moment {l r : ℕ × ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    {f : CountCall → ℝ} (hf : ∀ x, 0 ≤ f x)
    {m : ℝ} (hs : HasSum (fun i => f (i,true) * l i + f (i,false) * r i) m) :
    Integrable f (branchLaw l true + branchLaw r false) ∧
    (∫ x, f x ∂(branchLaw l true + branchLaw r false)) = m := by
  suffices hi : Integrable f (branchLaw l true + branchLaw r false) from
    ⟨hi,paired_integral hl hr hi hs⟩
  have h₁ (i) := mul_nonneg (hf (i,true)) (hl i)
  have h₂ (i) := mul_nonneg (hf (i,false)) (hr i)
  apply Integrable.add_measure
  · rw [branchLaw,integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hl _), Real.norm_of_nonneg (hf _)]
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hl _) (hf _))
      (fun i => by rw [mul_comm];exact le_add_of_nonneg_right (h₂ i)) hs.summable
  · rw [branchLaw,integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hr _), Real.norm_of_nonneg (hf _)]
    exact Summable.of_nonneg_of_le (fun i => mul_nonneg (hr _) (hf _))
      (fun i => by rw [mul_comm];exact le_add_of_nonneg_left (h₁ i)) hs.summable

theorem paired_even_map {l r A : ℕ × ℕ → ℝ} (hl : ∀ i, 0 ≤ l i) (hr : ∀ i, 0 ≤ r i)
    (he : ∀ i, l i + r i = A i) (Z : ℕ × ℕ → ℝ) :
    (branchLaw l true + branchLaw r false).map
      (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) =
    (branchLaw A true).map (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) := by
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,Measure.map_apply (measurable_of_countable _) hs]
  simp only [Measure.add_apply,branchLaw,Measure.sum_apply_of_countable,Measure.smul_apply,
    Measure.dirac_apply,smul_eq_mul,← ENNReal.tsum_add]
  apply tsum_congr
  intro i
  rw [← he i, ENNReal.ofReal_add (hl i) (hr i), add_mul]
  let F (x : CountCall) := ((countDuration x:ℝ), countScore Z x ^ 2)
  have heq : F (i,false) = F (i,true) := by simp [F,countDuration,countScore]
  by_cases hi : F (i,true) ∈ s
  · have ha : (i,true) ∈ F ⁻¹' s := hi
    have hb : (i,false) ∈ F ⁻¹' s := (show F (i,false) ∈ s by rw [heq];exact hi)
    rw [Set.indicator_of_mem ha,Set.indicator_of_mem hb]
    rfl
  · have ha : (i,true) ∉ F ⁻¹' s := hi
    have hb : (i,false) ∉ F ⁻¹' s := fun h => hi (heq ▸ (show F (i,false) ∈ s from h))
    rw [Set.indicator_of_notMem ha,Set.indicator_of_notMem hb]

end ThresholdHC.SharpConstants
end

/-! Terminal score, duration, and their relation to the count law. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem count_invalid {A B : ℕ × ℕ → ℝ} (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i)
    (hroot : A (0,0) = 0)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    (i : ℕ × ℕ) (hi : i.1 = 0 ∨ i.1 < i.2) : A i = 0 := by
  by_cases hj : i = (0,0)
  · exact hj.symm ▸ hroot
  have h : i.1 < i.2 := by simp only [Prod.ext_iff] at hj;omega
  have H := hf i
  have he (j : ℕ × ℕ) : predictive μ j i * B j = 0 := by
    unfold predictive
    split
    · next hu =>
      have hj' : j.1 < j.2 := by rcases hu with rfl|rfl <;> simp only at h <;> omega
      rw [show B j = 0 from continuation_valid μ A B hn hf _ _ hj',mul_zero]
    · exact zero_mul _
  simp [hj,he] at H
  linarith [(hn i).1,(hn i).2]

theorem countCallLaw_witness (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (A B Z : ℕ × ℕ → ℝ) (W V : ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      W * V ≤ (oneCoinDual μ).toReal ∧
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
  obtain ⟨_,_,_,_,A,B,Z,W,V,h₀,hroot,ht,hflow,hratio,hv,hq⟩ :=
    oneCoin_finite_inverse_moment μ hI
  have hs : HasSum (fun i => Z i ^ 2 * A i) V := by
    let f : Gap → ℝ := fun _ => 1/2
    obtain ⟨hf,_,_,_,_,hm⟩ := hq f measurable_const (fun d => by unfold f; norm_num)
    have he : signMean μ f = 1/2 := by simp [signMean,f]
    rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at hm
    convert hm using 1
    funext i
    rw [← (hf i).2.2]
    ring
  refine ⟨A,B,Z,W,V,h₀,hroot,ht,hflow,hratio,hv,?_⟩
  intro q hqm hqb
  obtain ⟨he,hL,hR,hw,hm,_⟩ := hq q hqm hqb
  let L := orientedMass μ q A
  let R := orientedMass μ (fun d => 1-q d) A
  have hl (i) : 0 ≤ L i := (he i).1
  have hr (i) : 0 ≤ R i := (he i).2.1
  let ν := countCallLaw μ A q
  have hp : IsProbabilityMeasure ν := by
    constructor
    unfold ν countCallLaw
    rw [Measure.add_apply,branchLaw_mass hl hL,branchLaw_mass hr hR,← ENNReal.ofReal_add
      (by norm_num) (by norm_num)]
    norm_num
  have hT := paired_nonneg_moment hl hr (f := fun x => (countDuration x:ℝ))
    (fun x => Nat.cast_nonneg _) (m := W) (by
      convert hw using 1
      funext i
      unfold countDuration L R
      by_cases hi : i.1 = 0
      · rw [← mul_add,(he i).2.2,count_invalid μ h₀ hroot hflow i (Or.inl hi)]
        ring
      · rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hi)]
        ring)
  have hZ := paired_nonneg_moment hl hr (f := fun x => countScore Z x ^ 2)
    (fun x => sq_nonneg _) (m := V) (by
      convert hs using 1
      funext i
      simp only [countScore, Bool.false_eq_true,ite_true,ite_false,neg_sq,← mul_add]
      exact congrArg (Z i ^ 2 * ·) (he i).2.2)
  have hz : MemLp (countScore Z) 2 ν :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr hZ.1
  refine ⟨hp,he,hT.1,hz,hT.2,hZ.2,?_,paired_even_map hl hr (fun i => (he i).2.2) Z⟩
  have hi := hz.integrable (by norm_num)
  have hu : (∫ x, 1/2 + countScore Z x ∂ν) = signMean μ q := by
    apply paired_integral hl hr ((integrable_const (μ := ν) (1/2 : ℝ)).add hi)
    simpa [countScore,sub_eq_add_neg,L,R] using hm
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hu
  exact (add_comm _ _).trans hu

end ThresholdHC.SharpConstants
end

/-! Expectations of arbitrary bounded tests of the truncated count call.
All discarded paths are represented by a single outcome (N,0). -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap)

def countCapped (Z : ℕ × ℕ → ℝ) (N : ℕ) (x : CountCall) : ℕ × ℝ :=
  (min (countDuration x) N, if countDuration x ≤ N then countScore Z x else 0)

theorem hasSum_count_triangle (N : ℕ) (F : ℕ × ℕ → ℝ)
    (h : ∀ i, i.1 = 0 ∨ i.1 < i.2 ∨ N < i.1 → F i = 0) :
    HasSum F (∑ n ∈ range N, ∑ k ∈ range (n+2), F (n+1,k)) := by
  let row (n : ℕ) := (range (n+2)).image (fun k => (n+1,k))
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint row := by
    intro n _ m _ hnm
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hj
    exact hnm (Nat.succ.inj (congrArg Prod.fst he).symm)
  have he : (∑ n ∈ range N, ∑ k ∈ range (n+2), F (n+1,k)) =
      ∑ i ∈ (range N).biUnion row, F i := by
    rw [Finset.sum_biUnion hd]
    apply Finset.sum_congr rfl
    intro n _
    exact (Finset.sum_image (fun _ _ _ _ e => congrArg Prod.snd e)).symm
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨n,k⟩ hi
  apply h
  by_contra! hh
  apply hi
  apply Finset.mem_biUnion.mpr
  refine ⟨n-1,mem_range.mpr (by simp only at hh;omega),Finset.mem_image.mpr ?_⟩
  simp only at hh
  exact ⟨k,mem_range.mpr (by omega),Prod.ext (by dsimp;omega) rfl⟩

theorem countCallLaw_capped_integral (μ : Measure Gap) (A B Z : ℕ × ℕ → ℝ) (q : Gap → ℝ)
    (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i) (hroot : A (0,0) = 0) (ht : HasSum A 1)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    (hq : ∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
      orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i)
    [IsProbabilityMeasure (countCallLaw μ A q)]
    (N : ℕ) (g : ℕ × ℝ → ℝ) (hg : ∃ M, ∀ i, |g i| ≤ M) :
    (∫ x, g (countCapped Z N x) ∂countCallLaw μ A q) = g (N,0) +
      ∑ n ∈ range N, ∑ k ∈ range (n+2),
        ((g (n+1,Z (n+1,k)) - g (N,0)) * orientedMass μ q A (n+1,k) +
         (g (n+1,-Z (n+1,k)) - g (N,0)) * orientedMass μ (fun d => 1-q d) A (n+1,k)) := by
  let L := orientedMass μ q A
  let R := orientedMass μ (fun d => 1-q d) A
  let F (i : ℕ × ℕ) := (g (countCapped Z N (i,true)) - g (N,0)) * L i +
    (g (countCapped Z N (i,false)) - g (N,0)) * R i
  have H := hasSum_count_triangle N F (by
    intro i hi
    rcases hi with h|h|h
    · have he := count_invalid μ hn hroot hf i (Or.inl h)
      simp [F,L,R,orientedMass,he]
    · have he := count_invalid μ hn hroot hf i (Or.inr h)
      simp [F,L,R,orientedMass,he]
    · have h' : N < max 1 i.1 := h.trans_le (le_max_right _ _)
      simp [F,countCapped,countDuration,min_eq_right h'.le,not_le.mpr h])
  have hi : Integrable (fun x => g (countCapped Z N x)) (countCallLaw μ A q) := by
    obtain ⟨M,hM⟩ := hg
    apply (integrable_const M).mono' (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact hM _
  apply paired_integral (fun i => (hq i).1) (fun i => (hq i).2.1) hi
  convert (ht.mul_left (g (N,0))).add H using 1
  · funext i
    unfold F L R
    rw [← (hq i).2.2]
    ring
  · rw [mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn'
    apply Finset.sum_congr rfl
    intro k _
    have h := mem_range.mp hn'
    simp [F,countCapped,countDuration,countScore,L,R,show 1 ≤ N by omega,
      show n+1 ≤ N from h]

end ThresholdHC.SharpConstants
end

/-! Uniform hard-budget upper bound on the iid space of actual terminal
states, with a single rule for all sign laws and all budgets. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter
open ThresholdHC.Tier6 (Gap signMean)

theorem oneCoin_completed_upper (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (A B Z : ℕ × ℕ → ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      ∀ L : ℝ, (oneCoinDual μ).toReal < L →
      ∀ᶠ b : ℕ in atTop, ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        ∃ _hp : IsProbabilityMeasure (countCallLaw μ A q),
          (∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
            orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i) ∧
          b * (∫ ω, completedLoss b (signMean μ q) (fun i => countCapped Z (b/4) (ω i))
            ∂Measure.infinitePi (fun _ : ℕ => countCallLaw μ A q)) < L := by
  obtain ⟨A,B,Z,W,V,h₀,hroot,ht,hflow,_,hv,hq⟩ := countCallLaw_witness μ hI
  refine ⟨A,B,Z,h₀,hroot,ht,hflow,?_⟩
  intro L hL
  let q₀ : Gap → ℝ := fun _ => 1/2
  obtain ⟨hp,_,hi,hz,hw,hv',_,he⟩ := hq q₀ measurable_const (fun d => by unfold q₀;norm_num)
  have hc : ∀ x, 1 ≤ (countDuration x:ℝ) := fun x =>
    by exact_mod_cast (show 1 ≤ countDuration x from le_max_left _ _)
  have hu := budget_truncated_uniform (μ := countCallLaw μ A q₀) hc (measurable_of_countable _)
    hi (measurable_of_countable _) hz (L := L) (by rw [hw,hv',mul_comm];exact hv.trans_lt hL)
  filter_upwards [hu] with b hb
  intro q hm hq'
  obtain ⟨hp',hn,_,_,_,_,hmean,he'⟩ := hq q hm hq'
  refine ⟨hp',hn,?_⟩
  have H := hb _ (he'.trans he.symm) _ (signMean_mem μ hm hq') hmean
  simpa only [completedLoss,countCapped,completedCount,Nat.cast_min,Nat.cast_le] using H

end ThresholdHC.SharpConstants
end

/-! Transfer from the law of iid count-state calls to a finite adaptive
sampling tree. Equality on one-call tests determines the entire iid risk.
The seeds are arbitrary finite random variables. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap signMean)

local notation "Tape" => ℕ → Bool

theorem count_rule_hard_tree (μ : Measure Gap) [IsProbabilityMeasure μ]
    {A B Z : ℕ × ℕ → ℝ}
    (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i) (hroot : A (0,0) = 0) (ht : HasSum A 1)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    {b : ℕ} (hb : 0 < b) (L : ℝ) (hL : 0 ≤ L)
    (hcall : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        ∃ _hp : IsProbabilityMeasure (countCallLaw μ A q),
          (∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
            orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i) ∧
          b * (∫ ω, completedLoss b (signMean μ q) (fun i => countCapped Z (b/4) (ω i))
            ∂Measure.infinitePi (fun _ : ℕ => countCallLaw μ A q)) < L)
    {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ]
    (C : S × (Tape) → ℕ) (Y : S × (Tape) → ℝ)
    (hc : Measurable C) (hy : Measurable Y) (hp : ∀ x, 1 ≤ C x)
    (hpath : ∀ s x y, (∀ j < C (s,x), x j = y j) → C (s,y) = C (s,x) ∧ Y (s,y) = Y (s,x))
    (hreal : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      ∀ g : ℕ × ℝ → ℝ,
      (∫ x, g (C x,Y x) ∂σ.prod (binaryTapeLaw μ q)) = g (b/4,0) +
        ∑ n ∈ range (b/4), ∑ k ∈ range (n+2),
          ((g (n+1,Z (n+1,k)) - g (b/4,0)) * orientedMass μ q A (n+1,k) +
           (g (n+1,-Z (n+1,k)) - g (b/4,0)) * orientedMass μ (fun d => 1-q d) A (n+1,k))) :
    L / (b:ℝ) ∈ hardTreeRiskSet μ (b:ℝ) := by
  apply completed_seed_hard_tree_risk μ σ C Y hp hpath (b := b) le_rfl
    (fun z => max 0 (min 1 (z + 1/2))) (by positivity)
  intro q hq hq'
  have := binaryTapeLaw_probability μ hq
  obtain ⟨hν,hh,hu⟩ := hcall q hq hq'
  let P := σ.prod (binaryTapeLaw μ q)
  let f (x : S × (Tape)) := (C x,Y x)
  let g := countCapped Z (b/4)
  have hm : Measurable f := hc.prodMk hy
  have he : P.map f = (countCallLaw μ A q).map g := by
    apply joint_law_of_bounded_integrals P _ f g hm (measurable_of_countable _)
    intro F hF
    exact (hreal q hq hq' F).trans (countCallLaw_capped_integral μ A B Z q hn hroot ht hf
      hh (b/4) F hF).symm
  have T := completedLoss_transfer P (countCallLaw μ A q) f g hm
    (measurable_of_countable _) he b (signMean μ q)
  have h := (lt_div_iff₀' (show (0:ℝ) < b by positivity)).mpr hu
  exact T.trans_le h.le

end ThresholdHC.SharpConstants
end
