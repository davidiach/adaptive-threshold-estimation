import ThresholdHC.SharpConstants.Attainment
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.HeatPaths

/-! # Independent decisions at arbitrary time and head-count states -/

noncomputable section

namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory

def flowSeedLaw (N : ℕ) (chance : ℕ × ℕ → ℝ) (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) :
    Measure (HeatSeed N) :=
  Measure.pi (fun i : Fin N × Fin (N+1) => bernoulliMeasure true false
    ⟨chance (i.1.val+1,i.2.val), h _⟩)

def flowSurvive (chance : ℕ × ℕ → ℝ) (x : ℕ → Bool) (n : ℕ) :=
  ∏ j ∈ Finset.range n, chance (j+1,heatHeads x (j+1))

theorem flowSeedLaw_probability (N : ℕ) (chance : ℕ × ℕ → ℝ)
    (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) : IsProbabilityMeasure (flowSeedLaw N chance h) := by
  unfold flowSeedLaw
  infer_instance

theorem flowActive_mass {N n : ℕ} (chance : ℕ × ℕ → ℝ) (h : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1)
    (x : ℕ → Bool) (hn : n ≤ N) :
    (flowSeedLaw N chance h).real (heatActive x n) = flowSurvive chance x n := by
  let idx : Fin n → Fin N × Fin (N+1) := fun j =>
    (⟨j.val, by omega⟩,
      ⟨heatHeads x (j.val+1), by have := heatHeads_le x (j.val+1); omega⟩)
  have hi : Function.Injective idx := by
    intro i j h
    exact Fin.ext (congrArg (fun t => t.1.val) h)
  let visited := Finset.univ.image idx
  have ha : heatActive (N := N) x n =
      (visited : Set (Fin N × Fin (N+1))).pi (fun _ => ({true} : Set Bool)) := by
    ext s
    constructor
    · intro hs i hi'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
      have h := hs j.val j.isLt
      rw [heatKeep, dite_eq_left (show j.val < N by omega)] at h
      exact h
    · intro hs j hj
      rw [heatKeep, dite_eq_left (show j < N by omega)]
      exact hs (idx ⟨j,hj⟩) (Finset.mem_image.mpr ⟨⟨j,hj⟩, Finset.mem_univ _, rfl⟩)
  rw [ha, Measure.real, flowSeedLaw, Measure.pi_pi_finset, ENNReal.toReal_prod,
    flowSurvive, Finset.prod_range]
  unfold visited
  rw [Finset.prod_image hi.injOn]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
    (by simp)

end ThresholdHC.SharpConstants
end

/-! # Exact stopped mass of the count-state rule on finite words

The weighted sum over binary paths is the Bayesian flow for either choice of
orientation. This is a finite identity and also covers zero-likelihood words.
-/

noncomputable section

namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)

def countChance (A B : ℕ × ℕ → ℝ) (i : ℕ × ℕ) := 1 - A i / (A i + B i)

theorem countChance_mem {A B : ℕ × ℕ → ℝ} (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i)
    (i : ℕ × ℕ) : countChance A B i ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := (stop_ratio (hn i).1 (hn i).2).1
  exact ⟨sub_nonneg.mpr hu,sub_le_self _ hl⟩

private theorem flowPad_snoc (c : ℕ × ℕ → ℝ) {n : ℕ} (w : Fin n → Bool) (a : Bool) :
    let y := heatPad (Fin.snoc w a : Fin (n+1) → Bool)
    flowSurvive c y n = flowSurvive c (heatPad w) n ∧
      heatHeads y (n+1) = heatHeads (heatPad w) n + (if a then 1 else 0) := by
  intro y
  have he (j : ℕ) (hj : j < n) : y j = heatPad w j := by
    unfold y heatPad
    rw [dite_eq_left (show j < n+1 by omega), dite_eq_left hj]
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Bool) a w ⟨j,hj⟩
  have hl : y n = a := by
    unfold y heatPad
    rw [dite_eq_left (Nat.lt_succ_self _)]
    exact Fin.snoc_last (α := fun _ : Fin (n+1) => Bool) a w
  constructor
  · apply Finset.prod_congr rfl
    intro j hj
    have hu := Finset.mem_range.mp hj
    rw [heatHeads_congr (x := y) (y := heatPad w) (n := j+1) (fun i hi => he i (by omega))]
  · rw [heatHeads, Finset.sum_range_succ, hl]
    exact congrArg (· + (if a then 1 else 0)) (heatHeads_congr he)

private def pathWeight (c : ℕ × ℕ → ℝ) (n k j : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, if heatHeads (heatPad w) n = k then flowSurvive c (heatPad w) j else 0

private theorem pathWeight_arrive (c : ℕ × ℕ → ℝ) (n k : ℕ) :
    pathWeight c (n+1) k n =
      pathWeight c n k n + (if k = 0 then 0 else pathWeight c n (k-1) n) := by
  unfold pathWeight
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp only [Fin.snocEquiv_apply, (flowPad_snoc c _ true).1, (flowPad_snoc c _ true).2,
    (flowPad_snoc c _ false).1, (flowPad_snoc c _ false).2, ite_true, Bool.false_eq_true,
    ite_false, Nat.add_zero]
  cases k <;> simp

private theorem pathWeight_live (c : ℕ × ℕ → ℝ) (n k : ℕ) :
    pathWeight c (n+1) k (n+1) = pathWeight c (n+1) k n * c (n+1,k) := by
  unfold pathWeight
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · next h => simp only [flowSurvive, Finset.prod_range_succ, h]
  · simp

private theorem pathWeight_outside (c : ℕ × ℕ → ℝ) (n k : ℕ) (h : n < k) :
    pathWeight c n k n = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  exact ite_eq_right (ne_of_lt ((heatHeads_le (heatPad w) n).trans_lt h))

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    (A B : ℕ × ℕ → ℝ) (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i)
    (hroot : A (0,0) = 0)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq in
private theorem pathWeight_step (n k t : ℕ) (ht : t = k ∨ t = k+1)
    (ih : pathWeight (countChance A B) n k n * wordLaw μ q n k / 2 =
      orientedMass μ q B (n,k)) :
    pathWeight (countChance A B) n k n * wordLaw μ q (n+1) t / 2 =
      signPredictive μ q (n,k) (n+1,t) * orientedMass μ q B (n,k) := by
  rw [← ih,signPredictive,ite_eq_left (by simpa using ht)]
  dsimp only
  by_cases hk : k ≤ n
  · by_cases hz : wordLaw μ q n k = 0
    · obtain ⟨_,hw,hc⟩ := wordLaw_valid μ hm hq
      have hh := hc n k hk
      have he : wordLaw μ q (n+1) t = 0 := by
        rcases ht with H|H <;> rw [H] <;> linarith [hw (n+1) k,hw (n+1) (k+1)]
      simp [he]
    field_simp
  · rw [pathWeight_outside _ _ _ (by omega)]
    ring

include hn hf hm hq in
private theorem pathWeight_reach (n k : ℕ)
    (ih : ∀ t, pathWeight (countChance A B) n t n * wordLaw μ q n t / 2 =
      orientedMass μ q B (n,t)) :
    pathWeight (countChance A B) (n+1) k n * wordLaw μ q (n+1) k / 2 =
      orientedMass μ q A (n+1,k) + orientedMass μ q B (n+1,k) := by
  have he := (oriented_transition μ A B hn hf q hm hq (n+1,k)).2.2.1
  rw [he,pathWeight_arrive]
  have low := pathWeight_step μ A B q hm hq n k k (.inl rfl) (ih k)
  cases k with
  | zero => simpa [parentStates] using low
  | succ k =>
    have high := pathWeight_step μ A B q hm hq n k (k+1) (.inr rfl) (ih k)
    simpa [parentStates,add_mul,add_div] using congrArg₂ (· + ·) low high

include hn hroot hf hm hq in
private theorem pathWeight_mass (n k : ℕ) :
    pathWeight (countChance A B) n k n * wordLaw μ q n k / 2 =
      orientedMass μ q B (n,k) := by
  induction n generalizing k with
  | zero =>
    have he := (oriented_transition μ A B hn hf q hm hq (0,k)).2.2.1
    have h (i : ℕ × ℕ) : signPredictive μ q i (0,k) = 0 := by simp [signPredictive]
    simp only [h,zero_mul,Finset.sum_const_zero,add_zero] at he
    cases k with
    | zero =>
      have hz : orientedMass μ q A (0,0) = 0 := by simp [orientedMass,hroot]
      simpa [pathWeight,heatHeads,flowSurvive,(wordLaw_valid μ hm hq).1,hz] using he.symm
    | succ k =>
      rw [pathWeight_outside _ _ _ (by omega),zero_mul,zero_div]
      simp only [Prod.mk.injEq, Nat.succ_ne_zero, and_false, ite_false] at he
      obtain ⟨ha,hb,_⟩ := oriented_transition μ A B hn hf q hm hq (0,k+1)
      linarith
  | succ n ih =>
    rw [pathWeight_live,show ∀ x y z : ℝ, x*y*z/2 = x*z/2*y from by intros;ring,
      pathWeight_reach μ A B hn hf q hm hq n k ih]
    exact (oriented_transition μ A B hn hf q hm hq (n+1,k)).2.2.2.2


include hn hroot hf hm hq in
theorem count_path_sum (n : ℕ) (g : ℕ → ℝ) :
    (∑ w : Fin (n+1) → Bool, let x := heatPad w; let k := heatHeads x (n+1)
      (flowSurvive (countChance A B) x n - flowSurvive (countChance A B) x (n+1)) *
        wordLaw μ q (n+1) k * g k) / 2 =
      ∑ k ∈ Finset.range (n+2), g k * orientedMass μ q A (n+1,k) := by
  let c := countChance A B
  have he (k : ℕ) : orientedMass μ q A (n+1,k) =
      (pathWeight c (n+1) k n - pathWeight c (n+1) k (n+1)) * wordLaw μ q (n+1) k / 2 := by
    have H := pathWeight_mass μ A B hn hroot hf q hm hq n
    unfold c
    rw [sub_mul,sub_div,pathWeight_reach μ A B hn hf q hm hq n k H,
      pathWeight_mass μ A B hn hroot hf q hm hq]
    ring
  simp_rw [he,pathWeight,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n+2))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hmem : heatHeads (heatPad w) (n+1) ∈ Finset.range (n+2) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (heatHeads_le _ _))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · simp only [ite_true,c]
    ring
  · intro j _ hj
    simp [Ne.symm hj]

end ThresholdHC.SharpConstants
end

/-! # Capped state-dependent scores on a stopped observable tape -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset

local notation "Tape" => ℕ → Bool
variable {N : ℕ}

def flowTapeCost (N : ℕ) (a : HeatSeed N × (Tape)) : ℕ := heatTapeCost N a

def flowTapeScore (N : ℕ) (Z : ℕ × ℕ → ℝ) (a : HeatSeed N × (Tape)) : ℝ :=
  let j := heatFirst a.1 a.2
  if j < N then Z (j+1,heatHeads a.2 (j+1)) else 0

theorem flowTapeCost_pos (hN : 0 < N) (a : HeatSeed N × (Tape)) : 1 ≤ flowTapeCost N a :=
  heatTapeCost_pos hN a

theorem flowTapeCost_le (a : HeatSeed N × (Tape)) : flowTapeCost N a ≤ N := heatTapeCost_le a

theorem flowTape_stopped (Z : ℕ × ℕ → ℝ) (s : HeatSeed N) (x y : Tape)
    (h : ∀ j < flowTapeCost N (s,x), x j = y j) :
    flowTapeCost N (s,y) = flowTapeCost N (s,x) ∧
    flowTapeScore N Z (s,y) = flowTapeScore N Z (s,x) := by
  change ∀ j < min N (heatFirst s x + 1), x j = y j at h
  have hx := heatFirst_le s x
  have hy := heatFirst_le s y
  have eq (m : ℕ) (hm : m ≤ min N (heatFirst s x+1)) :
      m ≤ heatFirst s y ↔ m ≤ heatFirst s x := by
    rw [← heatActive_iff,← heatActive_iff,heatActive_congr (N := N) (x := x) (y := y)
      (fun i (hi : i < m) => h i (hi.trans_le hm))]
  have he : heatFirst s y = heatFirst s x := by
    have h₀ := (eq (heatFirst s x) (by omega)).mpr le_rfl
    by_cases hlt : heatFirst s x < N
    · have h₁ := eq (heatFirst s x+1) (by omega)
      omega
    · omega
  simp only [flowTapeCost,heatTapeCost,flowTapeScore,he,true_and]
  by_cases hlt : heatFirst s x < N
  · rw [min_eq_right hlt] at h
    rw [heatHeads_congr h]
  · simp [hlt]

theorem measurable_flowTape (N : ℕ) (Z : ℕ × ℕ → ℝ) :
    Measurable (flowTapeCost N) ∧ Measurable (flowTapeScore N Z) := by
  let cut := fun a : HeatSeed N × (Tape) => (a.1,heatTapePrefix N a.2)
  have hc : Measurable cut := measurable_fst.prodMk ((heatTapePrefix_measurable N).comp measurable_snd)
  let pad := fun a : HeatSeed N × (Fin N → Bool) => (a.1,heatPad a.2)
  have he (a : HeatSeed N × (Tape)) :
      flowTapeCost N (pad (cut a)) = flowTapeCost N a ∧
      flowTapeScore N Z (pad (cut a)) = flowTapeScore N Z a := by
    exact flowTape_stopped Z a.1 a.2 (heatPad (heatTapePrefix N a.2))
      (fun j hj => heatTapePrefix_pad a.2 N j (hj.trans_le (flowTapeCost_le a)))
  rw [← show (flowTapeCost N ∘ pad) ∘ cut = flowTapeCost N from funext (fun a => (he a).1),
    ← show (flowTapeScore N Z ∘ pad) ∘ cut = flowTapeScore N Z from funext (fun a => (he a).2)]
  exact ⟨(measurable_of_finite _).comp hc,(measurable_of_finite _).comp hc⟩

theorem flowTape_partition (Z : ℕ × ℕ → ℝ) (g : ℕ × ℝ → ℝ) (s : HeatSeed N) (x : Tape) :
    g (flowTapeCost N (s,x),flowTapeScore N Z (s,x)) =
    g (N,0) + ∑ j ∈ range N, if heatFirst s x = j then
      g (j+1,Z (j+1,heatHeads x (j+1))) - g (N,0) else 0 := by
  by_cases h : heatFirst s x < N
  · rw [sum_eq_single_of_mem (heatFirst s x) (mem_range.mpr h)
        (fun j _ hj => ite_eq_right (Ne.symm hj))]
    simp [flowTapeCost,heatTapeCost,flowTapeScore,h]
  · rw [sum_eq_zero (fun j hj => ite_eq_right
        (show heatFirst s x ≠ j by have := mem_range.mp hj; omega))]
    simp [flowTapeCost,heatTapeCost,flowTapeScore,h,min_eq_left (show N ≤ heatFirst s x+1 by omega)]

end ThresholdHC.SharpConstants
end

/-!
# Exact expectation of a stopped rule with state-dependent payments

At an exit of depth n+1 the seed mass is the difference of two survival
probabilities. The payment and this mass both depend only on the observed
prefix. We use the forced-cap value as a baseline for every path.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open scoped Classical
local notation "Tape" => ℕ → Bool

private theorem flow_first_event (N n : ℕ) (x : Tape) :
    {s : HeatSeed N | heatFirst s x = n} = heatActive x n \ heatActive x (n+1) := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, heatActive_iff]
  omega

private theorem flow_first_congr (N n : ℕ) (x y : Tape)
    (h : ∀ i < n+1, x i = y i) :
    {s : HeatSeed N | heatFirst s x = n} = {s : HeatSeed N | heatFirst s y = n} := by
  rw [flow_first_event, flow_first_event,
    heatActive_congr (N := N) (m := n) (x := x) (y := y) (fun i hi => h i (by omega)),
    heatActive_congr (N := N) h]

theorem flow_first_mass {N n : ℕ} (chance : ℕ × ℕ → ℝ)
    (hc : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) (x : Tape) (hn : n < N) :
    (flowSeedLaw N chance hc).real {s | heatFirst s x = n} =
      flowSurvive chance x n - flowSurvive chance x (n+1) := by
  let _ := flowSeedLaw_probability N chance hc
  have hs : heatActive (N := N) x (n+1) ⊆ heatActive x n :=
    fun _ h i hi => h i (by omega)
  rw [flow_first_event, measureReal_sdiff hs (Set.toFinite _).measurableSet,
    flowActive_mass chance hc x hn.le, flowActive_mass chance hc x hn]

theorem flowTape_integral (N : ℕ) (chance : ℕ × ℕ → ℝ)
    (hc : ∀ i, chance i ∈ Set.Icc (0:ℝ) 1) (Z : ℕ × ℕ → ℝ)
    (P : Measure (Tape)) [IsProbabilityMeasure P] (p : ℕ → ℕ → ℝ)
    (hw : ∀ k (u : Tape), P.real {x | ∀ j < k, x j = u j} = p k (heatHeads u k))
    (g : ℕ × ℝ → ℝ) :
    (∫ a, g (flowTapeCost N a, flowTapeScore N Z a) ∂(flowSeedLaw N chance hc).prod P) =
      g (N,0) + ∑ n ∈ range N, ∑ w : Fin (n+1) → Bool,
        let x := heatPad w
        let k := heatHeads x (n+1)
        (flowSurvive chance x n - flowSurvive chance x (n+1)) * p (n+1) k *
          (g (n+1,Z (n+1,k)) - g (N,0)) := by
  let _ := flowSeedLaw_probability N chance hc
  let ν := (flowSeedLaw N chance hc).prod P
  let F (n : ℕ) (a : HeatSeed N × (Tape)) := if heatFirst a.1 a.2 = n then
    g (n+1,Z (n+1,heatHeads a.2 (n+1))) - g (N,0) else 0
  have he (n : ℕ) := seeded_prefix_integral (flowSeedLaw N chance hc) P p hw (n+1)
    (fun x => {s | heatFirst s x = n}) (flow_first_congr N n)
    (fun k _ => g (n+1,Z (n+1,k)) - g (N,0))
  have hf (n : ℕ) : F n = fun a : HeatSeed N × (Tape) =>
      @ite ℝ (a.1 ∈ {s | heatFirst s a.2 = n}) (Classical.propDecidable _)
        (g (n+1,Z (n+1,heatHeads a.2 (n+1))) - g (N,0)) 0 := by
    funext a
    by_cases h : heatFirst a.1 a.2 = n <;> simp [F,h]
  have hi (n : ℕ) (_ : n ∈ range N) : Integrable (F n) ν := by
    rw [hf]
    exact (he n).1
  have hp (a : HeatSeed N × (Tape)) :
      g (flowTapeCost N a, flowTapeScore N Z a) = g (N,0) + ∑ n ∈ range N, F n a :=
    flowTape_partition Z g a.1 a.2
  simp_rw [hp]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ hi), integral_const,
    probReal_univ, one_smul, integral_finsetSum _ hi]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [hf]
  simpa only [flow_first_mass chance hc _ (mem_range.mp hn), ← mul_assoc] using (he n).2

end ThresholdHC.SharpConstants
end
