import Mathlib.Probability.Independence.InfinitePi
import ThresholdHC.SharpConstants.FiniteCalls
import ThresholdHC.SharpConstants.FlowLaw
import ThresholdHC.SharpConstants.UnbiasedMinimum

/-!
# A single infinite private seed for a count-state call

The orientation bit and the independent continuation bits are sampled
before the tape. Every finite rectangle has exactly the seed law used
in the capped construction. The uncapped output is the eventual value
of the completed finite calls, using duration zero for an infinite path.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
local notation "Tape" => ℕ → Bool

abbrev InfiniteFlowSeed := Bool × ((ℕ × ℕ) → Bool)

def infiniteFlowBits (chance : ℕ × ℕ → ℝ) (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) :
    Measure ((ℕ × ℕ) → Bool) :=
  Measure.infinitePi (fun i : ℕ × ℕ => bernoulliMeasure true false
    ⟨chance (i.1+1,i.2), h _⟩)

instance infiniteFlowBits_probability (chance : ℕ × ℕ → ℝ)
    (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (infiniteFlowBits chance h) := by
  unfold infiniteFlowBits
  infer_instance

def flowBitsCut (N : ℕ) (s : (ℕ × ℕ) → Bool) : HeatSeed N :=
  fun i => s (i.1.val,i.2.val)

theorem flowBitsCut_map (chance : ℕ × ℕ → ℝ) (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) : (infiniteFlowBits chance h).map (flowBitsCut N) = flowSeedLaw N chance h := by
  let f := fun i : Fin N × Fin (N+1) => (i.1.val,i.2.val)
  have hi : Function.Injective f := by
    intro i j he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  unfold infiniteFlowBits flowBitsCut flowSeedLaw
  rw [Measure.map_infinitePi_infinitePi_of_inj hi,Measure.infinitePi_eq_pi]

def flowCut (N : ℕ) := Prod.map (Prod.map (id : Bool → Bool) (flowBitsCut N)) (id : (Tape) → (Tape))

theorem flowCut_measurable (N : ℕ) : Measurable (flowCut N) :=
  (measurable_id.prodMap (Measurable.of_eval (fun i => measurable_pi_apply (i.1.val,i.2.val)))).prodMap
    measurable_id

theorem flowCut_map (chance : ℕ × ℕ → ℝ) (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1)
    (N : ℕ) (P : Measure (Tape)) [IsProbabilityMeasure P] :
    ((orientationLaw.prod (infiniteFlowBits chance h)).prod P).map (flowCut N) =
      (orientationLaw.prod (flowSeedLaw N chance h)).prod P := by
  have hc : Measurable (flowBitsCut N) := Measurable.of_eval fun i =>
    measurable_pi_apply (i.1.val,i.2.val)
  unfold flowCut
  rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hc) measurable_id,
    ← Measure.map_prod_map _ _ measurable_id hc,Measure.map_id,Measure.map_id,flowBitsCut_map]

def flowSignedFinite (N : ℕ) (Z : ℕ × ℕ → ℝ) (a : (Bool × HeatSeed N) × (Tape)) : ℕ × ℝ :=
  let p := (a.1.2, if a.1.1 then a.2 else reverseTape a.2)
  (flowTapeCost N p, if a.1.1 then flowTapeScore N Z p else -flowTapeScore N Z p)

theorem flowSignedFinite_measurable (N : ℕ) (Z : ℕ × ℕ → ℝ) : Measurable (flowSignedFinite N Z) := by
  let f (a : (Bool × HeatSeed N) × (Tape)) :=
    (a.1.2, if a.1.1 then a.2 else reverseTape a.2)
  have he : MeasurableSet {a : (Bool × HeatSeed N) × (Tape) | a.1.1 = true} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton _)
  have hmf : Measurable f := (measurable_snd.comp measurable_fst).prodMk
    (Measurable.ite he measurable_snd (measurable_reverseTape.comp measurable_snd))
  have hs := (measurable_flowTape N Z).2.comp hmf
  exact ((measurable_flowTape N Z).1.comp hmf).prodMk (Measurable.ite he hs hs.neg)

def flowAt (N : ℕ) (Z : ℕ × ℕ → ℝ) := flowSignedFinite N Z ∘ flowCut N

private theorem flowAt_stable {N M : ℕ} (hm : N ≤ M) (Z : ℕ × ℕ → ℝ)
    (a : InfiniteFlowSeed × (Tape)) (he : (flowAt N Z a).1 < N) : flowAt M Z a = flowAt N Z a := by
  let x := if a.1.1 then a.2 else reverseTape a.2
  let s := a.1.2
  let j := heatFirst (flowBitsCut N s) x
  let k := heatFirst (flowBitsCut M s) x
  change min N (j+1) < N at he
  have heq (n : ℕ) (hn : n ≤ N) : n ≤ j ↔ n ≤ k := by
    unfold j k
    rw [← heatActive_iff, ← heatActive_iff]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [heatKeep,heatKeep,dite_eq_left (show i < N by omega),dite_eq_left (show i < M by omega)]
    rfl
  have hk : k = j := by
    have := heq j (by omega)
    have := heq (j+1) (by omega)
    omega
  change (min M (k+1), if a.1.1 then (if k < M then Z (k+1,heatHeads x (k+1)) else 0)
    else -(if k < M then Z (k+1,heatHeads x (k+1)) else 0)) =
    (min N (j+1), if a.1.1 then (if j < N then Z (j+1,heatHeads x (j+1)) else 0)
    else -(if j < N then Z (j+1,heatHeads x (j+1)) else 0))
  simp only [hk, show j < M by omega, show j < N by omega, min_eq_right (show j+1 ≤ M by omega),
    min_eq_right (show j+1 ≤ N by omega), ite_true]

/-- A zero duration records that no finite prefix has stopped. -/
def infiniteFlow (Z : ℕ × ℕ → ℝ) (a : InfiniteFlowSeed × (Tape)) : ℕ × ℝ := by
  classical
  exact if h : ∃ N, (flowAt N Z a).1 < N then flowAt h.choose Z a else (0,0)

theorem flowAt_terminal (Z : ℕ × ℕ → ℝ) (a : InfiniteFlowSeed × (Tape)) {N : ℕ}
    (h : (flowAt N Z a).1 < N) : infiniteFlow Z a = flowAt N Z a := by
  have he : ∃ n, (flowAt n Z a).1 < n := ⟨N,h⟩
  rw [infiniteFlow,dite_eq_left he]
  exact (flowAt_stable (le_max_left he.choose N) Z a he.choose_spec).symm.trans
    (flowAt_stable (le_max_right he.choose N) Z a h)

def flowResolve (N : ℕ) (v : ℕ × ℝ) : ℕ × ℝ := if v.1 < N then v else (0,0)

theorem flowResolve_measurable (N : ℕ) : Measurable (flowResolve N) :=
  Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_id measurable_const

theorem flowResolve_eventually (Z : ℕ × ℕ → ℝ) (a : InfiniteFlowSeed × (Tape)) :
    ∀ᶠ N in atTop, flowResolve N (flowAt N Z a) = infiniteFlow Z a := by
  by_cases h : ∃ n, (flowAt n Z a).1 < n
  · obtain ⟨n,hn⟩ := h
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [flowAt_stable hN Z a hn,flowAt_terminal Z a hn,flowResolve,ite_eq_left (hn.trans_le hN)]
  · exact Eventually.of_forall fun N => by
      rw [flowResolve,ite_eq_right (fun hh => h ⟨N,hh⟩),infiniteFlow,dite_eq_right h]

theorem measurable_infiniteFlow (Z : ℕ × ℕ → ℝ) : Measurable (infiniteFlow Z) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N a => flowResolve N (flowAt N Z a))
    (fun N => (flowResolve_measurable N).comp
      ((flowSignedFinite_measurable N Z).comp (flowCut_measurable N))) ?_
  exact tendsto_pi_nhds.mpr fun a => tendsto_const_nhds.congr'
    ((flowResolve_eventually Z a).mono fun _ he => he.symm)

theorem infiniteFlow_stopped (Z : ℕ × ℕ → ℝ) (s : InfiniteFlowSeed) (x y : Tape)
    (h0 : 0 < (infiniteFlow Z (s,x)).1)
    (h : ∀ j < (infiniteFlow Z (s,x)).1, x j = y j) :
    infiniteFlow Z (s,y) = infiniteFlow Z (s,x) := by
  obtain ⟨N,hN⟩ := (flowResolve_eventually Z (s,x)).exists
  rw [← hN,flowResolve] at h0
  split at h0
  · next he =>
    rw [flowAt_terminal Z _ he] at h ⊢
    have hy : flowAt N Z (s,y) = flowAt N Z (s,x) := by
      obtain ⟨b,t⟩ := s
      cases b <;> simp only [flowAt,Function.comp_apply,flowCut,Prod.map,id_eq,
        flowSignedFinite,Bool.false_eq_true,ite_true,ite_false,Prod.mk.injEq,neg_inj] at h ⊢
      · exact flowTape_stopped Z _ (reverseTape x) (reverseTape y)
          (fun j hj => congrArg Bool.not (h j hj))
      · exact flowTape_stopped Z _ x y h
    exact (flowAt_terminal Z (s,y) (by rw [hy]; exact he)).trans hy
  · exact (lt_irrefl _ h0).elim

end ThresholdHC.SharpConstants
end

/-!
# The uncapped call has the count-law distribution

The capped law holds with a single choice of private randomness.
Resolving only exits strictly before the cap gives pointwise convergence
on every tape. Bounded convergence then identifies the uncapped law,
which assigns zero mass to nontermination.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool

private theorem terminal_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (U : ℕ → α → ℕ × ℝ) (V : ℕ → β → ℕ × ℝ)
    (u : α → ℕ × ℝ) (v : β → ℕ × ℝ)
    (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n))
    (hu : Measurable u) (hv : Measurable v)
    (h₁ : ∀ x, ∀ᶠ n in atTop, U n x = u x)
    (h₂ : ∀ x, ∀ᶠ n in atTop, V n x = v x)
    (he : ∀ n (g : ℕ × ℝ → ℝ), Measurable g → (∀ y, |g y| ≤ 1) →
      (∫ x, g (U n x) ∂P) = ∫ y, g (V n y) ∂Q) : P.map u = Q.map v := by
  ext s hs
  rw [← ofReal_measureReal (μ := P.map u), ← ofReal_measureReal (μ := Q.map v)]
  apply congrArg ENNReal.ofReal
  let g := s.indicator (fun _ => (1:ℝ))
  have hg : Measurable g := measurable_const.indicator hs
  have hb (x : ℕ × ℝ) : |g x| ≤ 1 := by by_cases h : x ∈ s <;> simp [g,h]
  rw [← integral_indicator_one hs,← integral_indicator_one hs]
  change (∫ x, g x ∂P.map u) = ∫ y, g y ∂Q.map v
  rw [integral_map hu.aemeasurable hg.aestronglyMeasurable,
    integral_map hv.aemeasurable hg.aestronglyMeasurable]
  have hP : Tendsto (fun n => ∫ x, g (U n x) ∂P) atTop (𝓝 (∫ x, g (u x) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hg.comp (hU n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs]; exact hb _
    · exact tendsto_const_nhds.congr' ((h₁ x).mono fun _ h => congrArg g h.symm)
  have hQ : Tendsto (fun n => ∫ y, g (V n y) ∂Q) atTop (𝓝 (∫ y, g (v y) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (hg.comp (hV n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
    · rw [Real.norm_eq_abs]; exact hb _
    · exact tendsto_const_nhds.congr' ((h₂ y).mono fun _ h => congrArg g h.symm)
  exact tendsto_nhds_unique (hP.congr' (Eventually.of_forall fun n => he n g hg hb)) hQ

variable (μ : Measure Gap) [IsProbabilityMeasure μ] (A B Z : ℕ × ℕ → ℝ)
    (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i) (hroot : A (0,0) = 0) (ht : HasSum A 1)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)

include hroot ht hf in
private theorem flowAt_integral (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) [IsProbabilityMeasure (countCallLaw μ A q)]
    (ho : ∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
      orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i)
    (N : ℕ) (g : ℕ × ℝ → ℝ) (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    (∫ x, g (flowAt N Z x) ∂(orientationLaw.prod (infiniteFlowBits
      (countChance A B) (countChance_mem hn))).prod (binaryTapeLaw μ q)) =
    ∫ y, g (countCapped Z N y) ∂countCallLaw μ A q := by
  let ν := flowSeedLaw N (countChance A B) (countChance_mem hn)
  let _ : IsProbabilityMeasure ν := flowSeedLaw_probability _ _ _
  let P := binaryTapeLaw μ q
  let _ : IsProbabilityMeasure P := binaryTapeLaw_probability μ hm
  let _ : IsProbabilityMeasure (P.map reverseTape) :=
    (Measure.isProbabilityMeasure_map_iff measurable_reverseTape.aemeasurable).mpr inferInstance
  rw [countCallLaw_capped_integral μ A B Z q hn hroot ht hf ho N g ⟨1,hb⟩]
  change (∫ x, (g ∘ flowSignedFinite N Z) (flowCut N x)
    ∂(orientationLaw.prod (infiniteFlowBits (countChance A B) (countChance_mem hn))).prod P) = _
  rw [← integral_map (flowCut_measurable N).aemeasurable
    (hg.comp (flowSignedFinite_measurable N Z)).aestronglyMeasurable,flowCut_map]
  let F (a : HeatSeed N × (Tape)) := g (flowTapeCost N a, flowTapeScore N Z a)
  let G (a : HeatSeed N × (Tape)) := g (flowTapeCost N a, -flowTapeScore N Z a)
  have hprefix (s : HeatSeed N) (x y : Tape) (h : ∀ j < N, x j = y j) :
      F (s,x) = F (s,y) ∧ G (s,x) = G (s,y) := by
    obtain ⟨ht',hz⟩ := flowTape_stopped Z s x y
      (fun j hj => h j (hj.trans_le (flowTapeCost_le _)))
    simp only [F,G,ht',hz,and_self]
  have hsplit := orientation_integral ν P N F G hprefix
  have hleft := count_path_integral μ A B Z hn hroot hf N P q hm hq
    (binaryTapeLaw_word μ hm hq) g
  have hright := count_path_integral μ A B Z hn hroot hf N (P.map reverseTape)
    (fun d => 1-q d) (measurable_const.sub hm)
    (fun d => ⟨sub_nonneg.mpr (hq d).2,sub_le_self _ (hq d).1⟩)
    (reverseTape_word μ hm hq) (fun i => g (i.1,-i.2))
  have h (a : (Bool × HeatSeed N) × (Tape)) :
      (g ∘ flowSignedFinite N Z) a =
        if a.1.1 then F (a.1.2,a.2) else G (a.1.2,reverseTape a.2) := by
    cases he : a.1.1 <;> simp [flowSignedFinite,F,G,he]
  simp_rw [h]
  rw [hsplit]
  unfold F G ν
  rw [hleft,hright]
  simp only [neg_zero,Finset.sum_add_distrib]
  ring

include hn hroot ht hf in
/-- One seed distribution serves every sign kernel. The output is
measurable and stopped by `measurable_infiniteFlow` and
`infiniteFlow_stopped`. Positive duration means finite termination. -/
theorem infiniteFlow_realization :
    ∃ σ : Measure InfiniteFlowSeed, IsProbabilityMeasure σ ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      IsProbabilityMeasure (countCallLaw μ A q) →
      (∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
        orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i) →
      (∀ᵐ a ∂σ.prod (binaryTapeLaw μ q), 0 < (infiniteFlow Z a).1) ∧
      (σ.prod (binaryTapeLaw μ q)).map (infiniteFlow Z) =
        (countCallLaw μ A q).map (fun i => (countDuration i, countScore Z i)) := by
  let σ := orientationLaw.prod (infiniteFlowBits (countChance A B) (countChance_mem hn))
  refine ⟨σ,inferInstance,?_⟩
  intro q hm hq hp ho
  have hP := binaryTapeLaw_probability μ hm
  let p := σ.prod (binaryTapeLaw μ q)
  let f := fun i => (countDuration i, countScore Z i)
  have he : p.map (infiniteFlow Z) = (countCallLaw μ A q).map f := by
    refine terminal_map p (countCallLaw μ A q)
      (fun n a => flowResolve n (flowAt n Z a))
      (fun n a => flowResolve n (countCapped Z n a))
      (infiniteFlow Z) f (fun n => (flowResolve_measurable n).comp
        ((flowSignedFinite_measurable n Z).comp (flowCut_measurable n)))
      (fun _ => measurable_of_countable _) (measurable_infiniteFlow Z)
      (measurable_of_countable _) (flowResolve_eventually Z) ?_ ?_
    · intro a
      filter_upwards [eventually_gt_atTop (countDuration a)] with n hn'
      simp only [flowResolve,countCapped,min_eq_left hn'.le,ite_eq_left hn'.le,ite_eq_left hn',f]
    · intro n g hg hb
      exact flowAt_integral μ A B Z hn hroot ht hf q hm hq ho n (g ∘ flowResolve n)
        (hg.comp (flowResolve_measurable n)) (fun _ => hb _)
  refine ⟨ae_of_ae_map (p := fun v : ℕ × ℝ => 0 < v.1)
    (measurable_infiniteFlow Z).aemeasurable ?_,he⟩
  rw [he,ae_map_iff (measurable_of_countable f).aemeasurable
    (measurableSet_lt measurable_const measurable_fst)]
  exact ae_of_all _ fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

end ThresholdHC.SharpConstants
end

/-! Terminal moments transported from the count law to the actual tape. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory

theorem tape_optimal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ × ℝ} (hm : Measurable Y)
    {ν : Measure CountCall} {Z : ℕ × ℕ → ℝ} {θ W V : ℝ}
    (he : P.map Y = ν.map (fun x => (countDuration x,countScore Z x)))
    (hi : Integrable (fun x => (countDuration x:ℝ)) ν)
    (hz : MemLp (countScore Z) 2 ν)
    (hw : (∫ x, (countDuration x:ℝ) ∂ν) = W)
    (hv : (∫ x, countScore Z x ^ 2 ∂ν) = V)
    (hθ : (∫ x, countScore Z x ∂ν) + 1/2 = θ) :
    Integrable (fun x => ((Y x).1:ℝ)) P ∧ MemLp (fun x => (Y x).2) 2 P ∧
    (∫ x, ((Y x).1:ℝ) ∂P) = W ∧ (∫ x, (Y x).2 ∂P) + 1/2 = θ ∧
    variance (fun x => (Y x).2) P = V - (θ - 1/2)^2 := by
  let G := fun x => (countDuration x,countScore Z x)
  have hg : Measurable G := measurable_of_countable _
  have key (f : ℕ × ℝ → ℝ) (hf : Measurable f) :
      (∫ x, f (Y x) ∂P) = ∫ x, f (G x) ∂ν := by
    rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, he,
      integral_map hg.aemeasurable hf.aestronglyMeasurable]
  have hw' : Measurable (fun x : ℕ × ℝ => (x.1:ℝ)) := by fun_prop
  have hc : Integrable (fun x => ((Y x).1:ℝ)) P := by
    apply (integrable_map_measure hw'.aestronglyMeasurable hm.aemeasurable).mp
    rw [he]
    exact (integrable_map_measure hw'.aestronglyMeasurable hg.aemeasurable).mpr hi
  have hl : MemLp (fun x => (Y x).2) 2 P := by
    apply (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hm.aemeasurable).mp
    rw [he]
    exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hg.aemeasurable).mpr hz
  have hmean := (key Prod.snd measurable_snd).trans (eq_sub_of_add_eq hθ)
  refine ⟨hc,hl,(key _ hw').trans hw,by rw [hmean,sub_add_cancel],?_⟩
  have he2 := (key (fun p => p.2^2) (by fun_prop)).trans hv
  rw [variance_eq_sub hl]
  simp only [Pi.pow_apply]
  rw [he2,hmean]

end ThresholdHC.SharpConstants
end

/-! # The finite-moment optimum is achieved using one binary tape -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory
open ThresholdHC.Tier6 (Gap signMean)

theorem one_coin_tape (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (σ : Measure InfiniteFlowSeed) (Y : InfiniteFlowSeed × (ℕ → Bool) → ℕ × ℝ)
      (W V : ℝ), IsProbabilityMeasure σ ∧ Measurable Y ∧
      (∀ s x y, 0 < (Y (s,x)).1 → (∀ j < (Y (s,x)).1, x j = y j) → Y (s,y) = Y (s,x)) ∧
      V*W = (oneCoinDual μ).toReal ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let P := σ.prod (binaryTapeLaw μ q)
        (∀ᵐ a ∂P, 0 < (Y a).1) ∧ Integrable (fun x => ((Y x).1:ℝ)) P ∧
        MemLp (fun x => (Y x).2) 2 P ∧ (∫ x, ((Y x).1:ℝ) ∂P) = W ∧
        (∫ x, (Y x).2 ∂P) + 1/2 = signMean μ q ∧
        variance (fun x => (Y x).2) P = V - (signMean μ q - 1/2)^2 := by
  obtain ⟨A,B,Z,W,V,hn,hroot,ht,hf,_,he,hcall⟩ := optimal_count_law μ hI
  obtain ⟨σ,hσ,hreal⟩ := infiniteFlow_realization μ A B Z hn hroot ht hf
  refine ⟨σ,infiniteFlow Z,W,V,hσ,measurable_infiniteFlow Z,infiniteFlow_stopped Z,
    (mul_comm V W).trans he,?_⟩
  intro q hm hq
  have := binaryTapeLaw_probability μ hm
  obtain ⟨hp,ho,hi,hz,hw,hv,hθ,_⟩ := hcall q hm hq
  obtain ⟨ha,hmap⟩ := hreal q hm hq hp ho
  exact ⟨ha,tape_optimal_moments (measurable_infiniteFlow Z) hmap hi hz hw hv hθ⟩

end ThresholdHC.SharpConstants
end
