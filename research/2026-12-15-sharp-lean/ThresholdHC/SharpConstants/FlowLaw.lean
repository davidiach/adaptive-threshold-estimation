import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.FlowTapes
import ThresholdHC.SharpConstants.HeatPaths

/-! # A fair choice of orientation for the binary tape

One extra seed bit implements the two orientations without exposing the
hidden sign or gap. Only probabilities of finite cylinders enter the proof.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool

def reverseTape (x : Tape) : Tape := fun j => !(x j)

theorem measurable_reverseTape : Measurable reverseTape :=
  Measurable.of_eval fun j => (measurable_of_finite Bool.not).comp (measurable_pi_apply j)

private theorem reverseTape_add (x : Tape) (n : ℕ) :
    heatHeads (reverseTape x) n + heatHeads x n = n := by
  unfold heatHeads
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _j ∈ Finset.range n, 1 := by
      exact Finset.sum_congr rfl fun j _ => by cases h : x j <;> simp [reverseTape,h]
    _ = _ := by simp

theorem reverseTape_word (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (u : Tape) :
    ((binaryTapeLaw μ q).map reverseTape).real {x | ∀ j < n, x j = u j} =
      wordLaw μ (fun d => 1 - q d) n (heatHeads u n) := by
  have hc : MeasurableSet {x : Tape | ∀ j < n, x j = u j} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j) (measurableSet_singleton _)
  have he : reverseTape ⁻¹' {x | ∀ j < n, x j = u j} =
      {x | ∀ j < n, x j = reverseTape u j} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,reverseTape]
    exact forall_congr' fun j => forall_congr' fun _ => by cases x j <;> cases u j <;> decide
  rw [map_measureReal_apply measurable_reverseTape hc, he,binaryTapeLaw_word μ hm hq]
  change wordLaw μ q n (heatHeads (reverseTape u) n) = _
  unfold wordLaw
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have ha := reverseTape_add u n
  rw [show n - heatHeads (reverseTape u) n = heatHeads u n by omega,
    show n - heatHeads u n = heatHeads (reverseTape u) n by omega]
  ring

def orientationLaw : Measure Bool := bernoulliMeasure true false ⟨1/2, by norm_num⟩

instance : IsProbabilityMeasure orientationLaw := by
  unfold orientationLaw
  infer_instance

variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

theorem tape_prefix_integrable (ν : Measure (S × (Tape))) [IsFiniteMeasure ν]
    (F : S × (Tape) → ℝ) (N : ℕ)
    (hp : ∀ s x y, (∀ j < N, x j = y j) → F (s,x) = F (s,y)) :
    Measurable F ∧ Integrable F ν := by
  let cut := fun a : S × (Tape) => (a.1,fun j : Fin N => a.2 j.val)
  have hc : Measurable cut := measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp measurable_snd)
  let H := fun a : S × (Fin N → Bool) => F (a.1,heatPad a.2)
  have he : F = H ∘ cut := by
    funext a
    exact hp a.1 a.2 (heatPad (cut a).2) (fun j hj => by simp [cut,heatPad,hj])
  rw [he]
  have hi : Integrable H (ν.map cut) := Integrable.of_finite
  exact ⟨(measurable_of_finite H).comp hc,hi.comp_measurable hc⟩

theorem orientation_integral (σ : Measure S) [IsProbabilityMeasure σ]
    (P : Measure (Tape)) [IsProbabilityMeasure P] (N : ℕ)
    (F G : S × (Tape) → ℝ)
    (hp : ∀ s x y, (∀ j < N, x j = y j) → F (s,x) = F (s,y) ∧ G (s,x) = G (s,y)) :
    (∫ a, if a.1.1 then F (a.1.2,a.2) else G (a.1.2,reverseTape a.2)
        ∂(orientationLaw.prod σ).prod P) =
      (∫ a, F a ∂σ.prod P) / 2 + (∫ a, G a ∂σ.prod (P.map reverseTape)) / 2 := by
  let H (z : Bool × S × (Tape)) := if z.1 then F z.2 else G (z.2.1,reverseTape z.2.2)
  let e : (Bool × S) × (Tape) ≃ᵐ Bool × S × (Tape) := MeasurableEquiv.prodAssoc
  have he := measurePreserving_prodAssoc orientationLaw σ P
  have hI : Integrable H (orientationLaw.prod (σ.prod P)) := by
    rw [← he.map_eq,integrable_map_equiv]
    refine (tape_prefix_integrable _ (H ∘ e) N ?_).2
    rintro ⟨b,s⟩ x y h
    change (if b then F (s,x) else G (s,reverseTape x)) =
      (if b then F (s,y) else G (s,reverseTape y))
    split
    · exact (hp s x y h).1
    · exact (hp s (reverseTape x) (reverseTape y) fun j hj => congrArg Bool.not (h j hj)).2
  have hmap : σ.prod (P.map reverseTape) = (σ.prod P).map (Prod.map id reverseTape) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map σ P measurable_id measurable_reverseTape
  have hG := (tape_prefix_integrable (σ.prod P) G N fun s x y h => (hp s x y h).2).1
  change (∫ a, H (e a) ∂(orientationLaw.prod σ).prod P) = _
  rw [he.integral_comp' H, integral_prod H hI,orientationLaw,integral_bernoulliMeasure,
    hmap,integral_map (measurable_id.prodMap measurable_reverseTape).aemeasurable
      hG.aestronglyMeasurable]
  simp only [H,ite_true,Bool.false_eq_true,ite_false,smul_eq_mul,Prod.map,id_eq]
  ring

end ThresholdHC.SharpConstants
end

/-! # The truncated count rule implemented by one randomized binary call

The same finite seed law and the same two prefix functions work for every
sign kernel. A fresh fair bit selects whether to complement all the flips.
The observable output is the centered score, negated on that branch.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool

variable (μ : Measure Gap) [IsProbabilityMeasure μ] (A B Z : ℕ × ℕ → ℝ)
    (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i) (hroot : A (0,0) = 0)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)

include hroot hf in
theorem count_path_integral (N : ℕ)
    (P : Measure (Tape)) [IsProbabilityMeasure P]
    (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ k (u : Tape), P.real {x | ∀ j < k, x j = u j} = wordLaw μ q k (heatHeads u k))
    (g : ℕ × ℝ → ℝ) :
    (∫ a, g (flowTapeCost N a, flowTapeScore N Z a)
      ∂(flowSeedLaw N (countChance A B) (countChance_mem hn)).prod P) / 2 =
      g (N,0) / 2 + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n+2),
        (g (n+1,Z (n+1,k)) - g (N,0)) * orientedMass μ q A (n+1,k) := by
  rw [flowTape_integral N _ _ Z P _ hw g,add_div,Finset.sum_div]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun n _ => ?_)
  exact count_path_sum μ A B hn hroot hf q hm hq n (fun k => g (n+1,Z (n+1,k)) - g (N,0))

include hn hroot hf in
theorem count_call_realization {N : ℕ} (hN : 0 < N) :
    ∃ (σ : Measure (Bool × HeatSeed N)) (_ : IsProbabilityMeasure σ)
      (C : (Bool × HeatSeed N) × (Tape) → ℕ) (Y : (Bool × HeatSeed N) × (Tape) → ℝ),
      Measurable C ∧ Measurable Y ∧ (∀ x, 1 ≤ C x) ∧ (∀ x, C x ≤ N) ∧
      (∀ s x y, (∀ j < C (s,x), x j = y j) →
        C (s,y) = C (s,x) ∧ Y (s,y) = Y (s,x)) ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      ∀ g : ℕ × ℝ → ℝ,
      (∫ x, g (C x,Y x) ∂σ.prod (binaryTapeLaw μ q)) =
        g (N,0) + ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n+2),
          ((g (n+1,Z (n+1,k)) - g (N,0)) * orientedMass μ q A (n+1,k) +
           (g (n+1,-Z (n+1,k)) - g (N,0)) * orientedMass μ (fun d => 1-q d) A (n+1,k)) := by
  let ν := flowSeedLaw N (countChance A B) (countChance_mem hn)
  let _ : IsProbabilityMeasure ν := flowSeedLaw_probability _ _ _
  let f (a : (Bool × HeatSeed N) × (Tape)) :=
    (a.1.2, if a.1.1 then a.2 else reverseTape a.2)
  let C := flowTapeCost N ∘ f
  let Y (a : (Bool × HeatSeed N) × (Tape)) :=
    if a.1.1 then flowTapeScore N Z (f a) else -flowTapeScore N Z (f a)
  have he : MeasurableSet {a : (Bool × HeatSeed N) × (Tape) | a.1.1 = true} :=
    (measurable_fst.comp measurable_fst) (measurableSet_singleton _)
  have hmf : Measurable f := (measurable_snd.comp measurable_fst).prodMk
    (Measurable.ite he measurable_snd (measurable_reverseTape.comp measurable_snd))
  have hs := (measurable_flowTape N Z).2.comp hmf
  refine ⟨orientationLaw.prod ν,inferInstance,C,Y,(measurable_flowTape N Z).1.comp hmf,
    Measurable.ite he hs hs.neg,fun _ => flowTapeCost_pos hN _,fun _ => flowTapeCost_le _,?_,?_⟩
  · rintro ⟨b,s⟩ x y h
    cases b <;> simp only [C,Y,Function.comp_apply,f,Bool.false_eq_true,ite_false,ite_true,
      neg_inj] at h ⊢
    · exact flowTape_stopped Z s (reverseTape x) (reverseTape y)
        (fun j hj => congrArg Bool.not (h j hj))
    · exact flowTape_stopped Z s x y h
  · intro q hm hq g
    let P := binaryTapeLaw μ q
    let _ : IsProbabilityMeasure P := binaryTapeLaw_probability μ hm
    let _ : IsProbabilityMeasure (P.map reverseTape) :=
      (Measure.isProbabilityMeasure_map_iff measurable_reverseTape.aemeasurable).mpr inferInstance
    let F (a : HeatSeed N × (Tape)) := g (flowTapeCost N a, flowTapeScore N Z a)
    let G (a : HeatSeed N × (Tape)) := g (flowTapeCost N a, -flowTapeScore N Z a)
    have hprefix (s : HeatSeed N) (x y : Tape) (h : ∀ j < N, x j = y j) :
        F (s,x) = F (s,y) ∧ G (s,x) = G (s,y) := by
      obtain ⟨ht,hz⟩ := flowTape_stopped Z s x y
        (fun j hj => h j (hj.trans_le (flowTapeCost_le _)))
      simp only [F,G,ht,hz,and_self]
    have hsplit := orientation_integral ν P N F G hprefix
    have hleft := count_path_integral μ A B Z hn hroot hf N P q hm hq
      (binaryTapeLaw_word μ hm hq) g
    have hright := count_path_integral μ A B Z hn hroot hf N (P.map reverseTape)
      (fun d => 1-q d) (measurable_const.sub hm)
      (fun d => ⟨sub_nonneg.mpr (hq d).2,sub_le_self _ (hq d).1⟩)
      (reverseTape_word μ hm hq) (fun i => g (i.1,-i.2))
    have h (a : (Bool × HeatSeed N) × (Tape)) :
        g (C a,Y a) = if a.1.1 then F (a.1.2,a.2) else G (a.1.2,reverseTape a.2) := by
      cases hb : a.1.1 <;> simp [C,Y,f,F,G,hb]
    simp_rw [h]
    rw [hsplit]
    unfold F G ν
    rw [hleft,hright]
    simp only [neg_zero,Finset.sum_add_distrib]
    ring

end ThresholdHC.SharpConstants
end
