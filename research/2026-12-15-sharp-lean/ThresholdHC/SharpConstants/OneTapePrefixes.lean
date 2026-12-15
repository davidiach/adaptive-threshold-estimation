import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.List
import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.OneTape

/-!
# A randomized one-coin tree with a leaf for every censored prefix

A node splits its incoming seed mass between stopping and continuing.
A flip sends the same continuing seed mass to both children. The
sampling probabilities will be supplied by the likelihood of each word.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset

private theorem update_one (n : ℕ) :
    update (fun _ : Fin 1 => n) 0 (n+1) = fun _ => n+1 := by
  funext i
  rw [Subsingleton.elim i 0,update_self]

private theorem oneCoinSubtree {M m : ℕ} (e : Fin m ≃ {w : List Bool // w.length ≤ M})
    (r p : List Bool → ℝ)
    (hn : ∀ w, w.length ≤ M → 0 ≤ r w ∧ 0 ≤ p w)
    (hc : ∀ w, w.length < M → ∀ b : Bool, r (w ++ [b]) = r w - p w)
    (ht : ∀ w, w.length = M → p w = r w) :
    let q := fun i => p (e i).val
    let N := fun i (_ : Fin 1) => (e i).val.length
    let K := fun i (_ : Fin 1) => (e i).val.count true
    let S := fun w : List Bool => univ.filter (fun i => w <+: (e i).val)
    ∀ (d : ℕ) (w : List Bool), w.length + d = M →
      SamplingTree q N K (fun _ : Fin 1 => d) (r w)
        (fun _ => w.length) (fun _ => w.count true) (S w) := by
  intro q N K S d
  have hs (w : List Bool) (i : Fin m) : i ∈ S w ↔ ∃ v, w ++ v = (e i).val := by
    rw [show S w = univ.filter (fun i => w <+: (e i).val) from rfl,mem_filter]
    exact and_iff_right (mem_univ _)
  induction d with
  | zero =>
    intro w hw
    rw [add_zero] at hw
    let i := e.symm ⟨w,hw.le⟩
    have hi : (e i).val = w := by simp [i]
    have hS : S w = {i} := by
      ext l
      rw [hs,mem_singleton]
      constructor
      · rintro ⟨v,hv⟩
        have h := (e l).property
        rw [← hv,List.length_append] at h
        have hv' : v = [] := List.length_eq_zero_iff.mp (by omega)
        apply e.injective
        apply Subtype.ext
        rw [hi,← hv,hv',List.append_nil]
      · rintro rfl
        exact ⟨[],by rw [hi,List.append_nil]⟩
    rw [hS, ← ht w hw]
    simpa only [q,N,K,hi] using
      (SamplingTree.stop (q := q) (N := N) (K := K) (fun _ => 0) i)
  | succ d ih =>
    intro w hw
    have hw' : w.length < M := by omega
    let i := e.symm ⟨w,hw'.le⟩
    have hi : (e i).val = w := by simp [i]
    have hS : S w = {i} ∪ (S (w ++ [false]) ∪ S (w ++ [true])) := by
      ext l
      rw [hs,mem_union,mem_singleton,mem_union,hs,hs]
      constructor
      · rintro ⟨v,hv⟩
        cases v with
        | nil =>
          left
          apply e.injective
          apply Subtype.ext
          rw [hi,← hv,List.append_nil]
        | cons b v =>
          cases b
          · exact Or.inr (Or.inl ⟨v,by simpa using hv⟩)
          · exact Or.inr (Or.inr ⟨v,by simpa using hv⟩)
      · rintro (rfl | ⟨v,hv⟩ | ⟨v,hv⟩)
        · exact ⟨[],by rw [hi,List.append_nil]⟩
        · exact ⟨false::v,by simpa using hv⟩
        · exact ⟨true::v,by simpa using hv⟩
    have hd : Disjoint (S (w ++ [false])) (S (w ++ [true])) := by
      apply Finset.disjoint_left.mpr
      intro l hl hl'
      obtain ⟨v,hv⟩ := (hs _ _).mp hl
      obtain ⟨u,hu⟩ := (hs _ _).mp hl'
      have h := hv.trans hu.symm
      simp only [List.append_assoc,List.cons_append,List.nil_append] at h
      cases List.append_cancel_left h
    have hdis : Disjoint {i} (S (w ++ [false]) ∪ S (w ++ [true])) := by
      have hnot (b : Bool) : i ∉ S (w ++ [b]) := by
        rw [hs]
        rintro ⟨v,hv⟩
        have h := congrArg List.length hv
        simp only [hi,List.length_append,List.length_cons,List.length_nil] at h
        omega
      exact disjoint_singleton_left.mpr fun h => (mem_union.mp h).elim (hnot false) (hnot true)
    have htail := ih (w ++ [false]) (by simp; omega)
    have hhead := ih (w ++ [true]) (by simp; omega)
    rw [hc _ hw' false,List.length_append,List.count_append] at htail
    rw [hc _ hw' true,List.length_append,List.count_append] at hhead
    have hf : SamplingTree q N K (fun _ => d+1) (r w - p w)
        (fun _ => w.length) (fun _ => w.count true) (S (w ++ [false]) ∪ S (w ++ [true])) := by
      rw [← update_one d]
      apply SamplingTree.flip 0 hd
      · rw [update_one]; simpa using htail
      · rw [update_one,update_one]; simpa using hhead
    have hstop : SamplingTree q N K (fun _ => d+1) (p w)
        (fun _ => w.length) (fun _ => w.count true) {i} := by
      simpa only [q,N,K,hi] using
        (SamplingTree.stop (q := q) (N := N) (K := K) (fun _ => d+1) i)
    have hr : 0 ≤ r w - p w := by
      rw [← hc _ hw' true]
      exact (hn _ (by simp; omega)).1
    rw [hS]
    simpa only [add_sub_cancel] using SamplingTree.randomize (hn _ hw'.le).2 hr hdis hstop hf

theorem oneCoinTree (M : ℕ) (r p : List Bool → ℝ) (hr : r [] = 1)
    (hn : ∀ w, w.length ≤ M → 0 ≤ r w ∧ 0 ≤ p w)
    (hc : ∀ w, w.length < M → ∀ b : Bool, r (w ++ [b]) = r w - p w)
    (ht : ∀ w, w.length = M → p w = r w) :
    ∃ (m : ℕ) (e : Fin m ≃ {w : List Bool // w.length ≤ M}),
      SamplingTree (fun i => p (e i).val) (fun i _ => (e i).val.length)
        (fun i _ => (e i).val.count true) (fun _ : Fin 1 => M) 1 0 0 univ := by
  let _ := (List.finite_length_le Bool M).fintype
  let e := (Fintype.equivFin {w : List Bool // w.length ≤ M}).symm
  refine ⟨_,e,?_⟩
  have h := oneCoinSubtree e r p hn hc ht M [] (by simp)
  simpa [hr] using! h

end ThresholdHC.SharpConstants
end

/-!
# Observed prefixes of one stopped binary tape

A value of zero for the stopping time denotes failure to stop. Such a
path is censored at every finite horizon. Within a terminal word the
remaining private randomness is independent of the tape.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set

local notation "Tape" => ℕ → Bool
variable {S : Type} [MeasurableSpace S] (Y : S × (Tape) → ℕ × ℝ)
  (hm : Measurable Y)
  (hs : ∀ s x y, 0 < (Y (s,x)).1 → (∀ j < (Y (s,x)).1, x j = y j) → Y (s,y) = Y (s,x))

def seenTime (M : ℕ) (a : S × (Tape)) : ℕ :=
  if (Y a).1 = 0 then M else min (Y a).1 M

def seenWord (M : ℕ) (a : S × (Tape)) : {w : List Bool // w.length ≤ M} :=
  ⟨List.ofFn fun i : Fin (seenTime Y M a) => a.2 i, by simp [seenTime]; split <;> omega⟩

def fillWord (w : List Bool) (i : ℕ) : Bool := w[i]?.getD false

def seenSeeds (M : ℕ) (w : List Bool) : Set S :=
  {s | seenTime Y M (s,fillWord w) = w.length}

def reachSeeds (M : ℕ) (w : List Bool) : Set S :=
  {s | w.length ≤ seenTime Y M (s,fillWord w)}

include hm in
theorem seenSeeds_measurable (M : ℕ) (w : List Bool) : MeasurableSet (seenSeeds Y M w) := by
  have hh : Measurable (fun s : S => (Y (s,fillWord w)).1) :=
    (hm.comp (measurable_id.prodMk measurable_const)).fst
  exact (Measurable.ite (hh (measurableSet_singleton 0)) measurable_const
    (hh.min measurable_const)) (measurableSet_singleton w.length)

include hm in
theorem reachSeeds_measurable (M : ℕ) (w : List Bool) : MeasurableSet (reachSeeds Y M w) := by
  have hh : Measurable (fun s : S => (Y (s,fillWord w)).1) :=
    (hm.comp (measurable_id.prodMk measurable_const)).fst
  exact (Measurable.ite (hh (measurableSet_singleton 0)) measurable_const
    (hh.min measurable_const)) (measurableSet_Ici (a := w.length))

omit [MeasurableSpace S] in
include hs in
private theorem seen_prefix_eq (M : ℕ) (s : S) (x y : Tape)
    (n : ℕ) (h : ∀ j < n, x j = y j)
    (hx : seenTime Y M (s,x) ≤ n) (hx' : seenTime Y M (s,x) < M) :
    Y (s,y) = Y (s,x) := by
  unfold seenTime at hx hx'
  split at hx' <;> split at hx <;> try omega
  exact hs s x y (by omega) (fun j hj => h j (by omega))

omit [MeasurableSpace S] in
include hs in
theorem reachSeeds_child (M : ℕ) (w : List Bool) (hw : w.length < M) (b : Bool) :
    reachSeeds Y M (w ++ [b]) = reachSeeds Y M w \ seenSeeds Y M w := by
  let x := fillWord w
  let y := fillWord (w ++ [b])
  have he (j) (hj : j < w.length) : x j = y j := by
    unfold x y fillWord
    rw [List.getElem?_append_left hj]
  ext s
  change (w ++ [b]).length ≤ seenTime Y M (s,y) ↔
    w.length ≤ seenTime Y M (s,x) ∧ ¬ seenTime Y M (s,x) = w.length
  rw [List.length_append,List.length_singleton]
  by_cases hx : seenTime Y M (s,x) ≤ w.length
  · have hh := seen_prefix_eq Y hs M s x y _ he hx (hx.trans_lt hw)
    have ht : seenTime Y M (s,y) = seenTime Y M (s,x) := by simp only [seenTime,hh]
    omega
  by_cases hy : seenTime Y M (s,y) ≤ w.length
  · have hh := seen_prefix_eq Y hs M s y x _ (fun j h => (he j h).symm) hy (hy.trans_lt hw)
    have ht : seenTime Y M (s,x) = seenTime Y M (s,y) := by simp only [seenTime,hh]
    omega
  omega

omit [MeasurableSpace S] in
theorem reachSeeds_end (M : ℕ) (w : List Bool) (hw : w.length = M) :
    seenSeeds Y M w = reachSeeds Y M w := by
  ext s
  simp only [seenSeeds,reachSeeds,mem_ofPred,seenTime,hw]
  split <;> omega

omit [MeasurableSpace S] in
theorem seenWord_iff (M : ℕ) (a : S × (Tape)) (w : {w : List Bool // w.length ≤ M}) :
    seenWord Y M a = w ↔ seenTime Y M a = w.val.length ∧
      (List.ofFn fun i : Fin w.val.length => a.2 i) = w.val := by
  rw [Subtype.ext_iff]
  change (List.ofFn fun i : Fin (seenTime Y M a) => a.2 i) = w.val ↔ _
  constructor
  · intro h
    have hh := congrArg List.length h
    rw [List.length_ofFn] at hh
    exact ⟨hh,by rw [← hh]; exact h⟩
  · rintro ⟨h,h'⟩
    rw [h]
    exact h'

theorem tape_eq_of_word (x : Tape) (w : List Bool)
    (h : (List.ofFn fun i : Fin w.length => x i) = w) :
    ∀ j < w.length, x j = fillWord w j := by
  intro j hj
  unfold fillWord
  conv_rhs => rw [← h]
  simp [hj]

omit [MeasurableSpace S] in
include hs in
theorem seenWord_event (M : ℕ) (w : {w : List Bool // w.length ≤ M}) :
    {a | seenWord Y M a = w} = seenSeeds Y M w.val ×ˢ
      {x : Tape | (List.ofFn fun i : Fin w.val.length => x i) = w.val} := by
  ext ⟨s,x⟩
  simp only [mem_ofPred,seenWord_iff,mem_prod,seenSeeds]
  refine and_congr_left fun hh => ?_
  have he := tape_eq_of_word x _ hh
  by_cases h : Y (s,x) = Y (s,fillWord w.val)
  · simp only [seenTime,h]
  have hx : w.val.length ≤ seenTime Y M (s,x) := by
    by_contra! h'
    exact h (seen_prefix_eq Y hs M s _ _ _ he h'.le (h'.trans_le w.property)).symm
  have hy : w.val.length ≤ seenTime Y M (s,fillWord w.val) := by
    by_contra! h'
    exact h (seen_prefix_eq Y hs M s _ _ _ (fun j hj => (he j hj).symm) h'.le (h'.trans_le w.property))
  by_cases hw : w.val.length = M
  · simp only [seenTime] at *
    split_ifs at * <;> omega
  constructor
  · intro ht
    exact False.elim (h (seen_prefix_eq Y hs M s _ _ _ he ht.le
      (ht.trans_lt (lt_of_le_of_ne w.property hw))).symm)
  · intro ht
    exact False.elim (h (seen_prefix_eq Y hs M s _ _ _ (fun j hj => (he j hj).symm) ht.le
      (ht.trans_lt (lt_of_le_of_ne w.property hw))))

omit [MeasurableSpace S] in
include hs in
theorem seenWord_output (M : ℕ) (w : List Bool) (hw : w.length < M)
    (a : S × (Tape)) (ha : a ∈ seenSeeds Y M w ×ˢ {x | (List.ofFn fun i : Fin w.length => x i) = w}) :
    Y a = Y (a.1,fillWord w) := by
  have hh : seenTime Y M (a.1,fillWord w) = w.length := ha.1
  exact seen_prefix_eq Y hs M a.1 (fillWord w) a.2 w.length
    (fun j hj => (tape_eq_of_word _ w ha.2 j hj).symm) hh.le (hh.trans_lt hw)

end ThresholdHC.SharpConstants
end

/-!
# Private randomness on a fixed one-coin prefix

Within a product rectangle where the output depends only on the private
seed, its normalized law is independent of the binary tape distribution.
The prefix probability includes impossible words.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool

theorem oneCoin_fiber {S : Type} [MeasurableSpace S] (σ : Measure S)
    [IsProbabilityMeasure σ] (U : Set S) (hu : MeasurableSet U)
    (x : S → ℝ) (hx : Measurable x) :
    ∃ ν : Measure ℝ, ∀ (P : Measure (Tape)) [IsProbabilityMeasure P] (V : Set (Tape)),
      MeasurableSet V → ∀ X : S × (Tape) → ℝ, Measurable X →
      (∀ a ∈ U ×ˢ V, X a = x a.1) →
      ((σ.prod P).restrict (U ×ˢ V)).map X = (σ.prod P (U ×ˢ V)) • ν := by
  refine ⟨(σ U)⁻¹ • (σ.restrict U).map x,?_⟩
  intro P _ V hv X hX he
  ext B hB
  have hh : X ⁻¹' B ∩ U ×ˢ V = (x ⁻¹' B ∩ U) ×ˢ V := by
    ext a
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨⟨by simpa only [Set.mem_preimage,he a h'] using h,h'.1⟩,h'.2⟩
    · rintro ⟨⟨h,h'⟩,h''⟩
      exact ⟨by simpa only [Set.mem_preimage,he a ⟨h',h''⟩] using h,⟨h',h''⟩⟩
  rw [Measure.map_apply hX hB,Measure.restrict_apply (hX hB),hh,
    Measure.prod_prod,Measure.prod_prod,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply hx hB,Measure.restrict_apply' hu,smul_eq_mul,smul_eq_mul]
  by_cases h : σ U = 0
  · have hh' : σ (x ⁻¹' B ∩ U) = 0 :=
      measure_mono_null Set.inter_subset_right h
    simp [h,hh']
  · calc
      _ = σ U * (σ U)⁻¹ * (σ (x ⁻¹' B ∩ U)*P V) := by
        rw [ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_mul]
      _ = _ := by ac_rfl

private theorem oneCoin_count (n : ℕ) (u : Tape) :
    (∑ j ∈ Finset.range n, if u j then 1 else 0) =
      (List.ofFn fun i : Fin n => u i).count true := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ',List.ofFn_succ,List.count_cons]
    simpa only [Fin.val_zero,Fin.val_succ,beq_iff_eq] using
      congrArg (· + if u 0 then 1 else 0) (ih (fun j => u (j+1)))

theorem oneCoin_word (μ : Measure Gap) [IsProbabilityMeasure μ] {f : Gap → ℝ}
    (hf : Measurable f) (hv : ∀ d, f d ∈ Set.Icc (0:ℝ) 1) (w : List Bool) :
    let V := {x : Tape | (List.ofFn fun i : Fin w.length => x i) = w}
    MeasurableSet V ∧ (binaryTapeLaw μ f).real V = wordLaw μ f w.length (w.count true) := by
  intro V
  let u (j : ℕ) := if h : j < w.length then w.get ⟨j,h⟩ else false
  have hu : (List.ofFn fun i : Fin w.length => u i) = w := by
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get w)
    funext i
    simp [u]
  have he : V = {x : Tape | ∀ j < w.length, x j = u j} := by
    ext x
    constructor
    · intro h j hj
      change (List.ofFn fun i : Fin w.length => x i) = w at h
      exact congrFun (List.ofFn_injective (h.trans hu.symm)) ⟨j,hj⟩
    · intro h
      exact (congrArg List.ofFn (funext fun i : Fin w.length => h i i.isLt)).trans hu
  rw [he,binaryTapeLaw_word μ hf hv,oneCoin_count,hu]
  refine ⟨?_,rfl⟩
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply j) (measurableSet_singleton _)

end ThresholdHC.SharpConstants
end

/-! Any measurable one-coin rule with the stopping property below
has finite observed prefixes, even with a continuous private seed. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool

theorem one_coin_prefixes (μ : Measure Gap) [IsProbabilityMeasure μ]
    {S : Type} [MeasurableSpace S] (σ : Measure S) [IsProbabilityMeasure σ]
    (Y : S × (Tape) → ℕ × ℝ) (hm : Measurable Y)
    (hs : ∀ s x y, 0 < (Y (s,x)).1 → (∀ j < (Y (s,x)).1, x j = y j) → Y (s,y) = Y (s,x))
    (ht : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      ∀ᵐ a ∂σ.prod (binaryTapeLaw μ f), 0 < (Y a).1) :
    HasAdaptivePrefixes μ (fun f => σ.prod (binaryTapeLaw μ f)) (fun a => (Y a).1)
      (fun a => (Y a).2 + 1/2) := by
  intro M _
  let r (w : List Bool) := σ.real (reachSeeds Y M w)
  let p (w : List Bool) := σ.real (seenSeeds Y M w)
  have hr : r [] = 1 := by simp [r,reachSeeds]
  have hc (w : List Bool) (hw : w.length < M) (b : Bool) : r (w++[b]) = r w-p w := by
    unfold r p
    rw [reachSeeds_child Y hs M w hw b]
    exact measureReal_sdiff (fun s h => le_of_eq (Eq.symm h)) (seenSeeds_measurable Y hm M w)
  have hl (w : List Bool) (hw : w.length = M) : p w = r w := by
    unfold p r
    rw [reachSeeds_end Y M w hw]
  obtain ⟨m,e,tree⟩ := oneCoinTree M r p hr
    (fun _ _ => ⟨measureReal_nonneg,measureReal_nonneg⟩) hc hl
  let leaf := fun a => e.symm (seenWord Y M a)
  let V (w : List Bool) := {x : Tape | (List.ofFn fun i : Fin w.length => x i) = w}
  have hev (i : Fin m) :
      {a | leaf a = i} = seenSeeds Y M (e i).val ×ˢ V (e i).val := by
    simp only [leaf,Equiv.symm_apply_eq]
    exact seenWord_event Y hs M (e i)
  have hmleaf : Measurable leaf := by
    apply measurable_to_countable'
    intro i
    change MeasurableSet {a | leaf a = i}
    rw [hev]
    exact (seenSeeds_measurable Y hm _ _).prod (oneCoin_word μ (f := fun _ => 0)
      measurable_const (fun _ => ⟨le_rfl,zero_le_one⟩) _).1
  let x (i : Fin m) (s : S) := (Y (s,fillWord (e i).val)).2 + 1/2
  have hx (i) : Measurable (x i) :=
    ((hm.comp (measurable_id.prodMk measurable_const)).snd.add measurable_const)
  choose ν hν using fun i : Fin m =>
    oneCoin_fiber σ _ (seenSeeds_measurable Y hm M (e i).val) _ (hx i)
  refine ⟨m,1,_,_,_,_,leaf,ν,tree,hmleaf,?_⟩
  intro f hf hv
  have := binaryTapeLaw_probability μ hf
  constructor
  · filter_upwards [ht f hf hv] with a ha
    simp only [leaf,Equiv.apply_symm_apply,seenWord,List.length_ofFn,
      seenTime,ite_eq_right ha.ne',Nat.cast_min,sum_const,card_univ,Fintype.card_fin,one_smul]
  · intro i
    dsimp only
    rw [hev]
    obtain ⟨hV,hword⟩ := oneCoin_word μ hf hv (e i).val
    constructor
    · simp only [Measure.real,Measure.prod_prod, ENNReal.toReal_mul,prod_const,card_univ,
        Fintype.card_fin,pow_one]
      exact congrArg (p (e i).val * ·) hword
    intro hlt
    simp only [sum_const,card_univ,Fintype.card_fin,one_smul,Nat.cast_lt] at hlt
    refine hν i _ _ hV _ (hm.snd.add measurable_const) ?_
    intro a ha
    dsimp only [x]
    rw [seenWord_output Y hs M _ hlt a ha]

end ThresholdHC.SharpConstants
end

/-! # The variance–work minimum over all adaptive prefix experiments -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

def unbiasedProducts (μ : Measure Gap) : Set ℝ :=
  {z | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : (Gap → ℝ) → Measure Ω)
      (T : Ω → ℕ) (X : Ω → ℝ) (W V : ℝ),
    HasAdaptivePrefixes μ ν T X ∧ Measurable T ∧ Measurable X ∧
    0 ≤ W ∧ 0 ≤ V ∧ z = V*W ∧
    ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      IsProbabilityMeasure (ν f) ∧ (∫ ω, X ω ∂ν f) = signMean μ f ∧
      (∫⁻ ω, ENNReal.ofReal (T ω:ℝ) ∂ν f) ≤ ENNReal.ofReal W ∧
      (∫⁻ ω, ENNReal.ofReal ((X ω-signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal V}

/-- One observed coin attains the minimum over the class allowing
interleaved adaptive sampling of arbitrarily many coins. -/
theorem unbiased_minimum (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    IsLeast (unbiasedProducts μ) (oneCoinDual μ).toReal := by
  constructor
  · obtain ⟨σ,Y,W,V,hσ,hm,hs,he,hcall⟩ := one_coin_tape μ hI
    let P := fun q => σ.prod (binaryTapeLaw μ q)
    let T := fun a => (Y a).1
    let Z := fun a => (Y a).2
    let X := fun a => Z a + 1/2
    have hh := one_coin_prefixes μ σ Y hm hs (fun q hq hv => (hcall q hq hv).1)
    have hX : Measurable X := hm.snd.add measurable_const
    have hfair := hcall (fun _ => 1/2) measurable_const (fun _ => by norm_num)
    have hw : 0 ≤ W := (integral_nonneg (μ := P (fun _ => 1/2))
      (f := fun a => (T a:ℝ)) (fun _ => by positivity)).trans_eq hfair.2.2.2.1
    have hv : 0 ≤ V := (variance_nonneg Z (P (fun _ => 1/2))).trans
      (hfair.2.2.2.2.2.le.trans (sub_le_self _ (sq_nonneg _)))
    refine ⟨_,_,P,T,X,W,V,hh,hm.fst,hX,hw,hv,he.symm,?_⟩
    intro q hq hvalid
    have := binaryTapeLaw_probability μ hq
    have hp : IsProbabilityMeasure (P q) := by unfold P; infer_instance
    obtain ⟨_,hi,hz,hw',hθ,hv'⟩ := hcall q hq hvalid
    have hmean : (∫ a, X a ∂P q) = signMean μ q := by
      unfold X Z P
      rw [integral_add (hz.integrable one_le_two) (integrable_const _),integral_const,
        probReal_univ,one_smul]
      exact hθ
    refine ⟨hp,hmean,?_,?_⟩
    · have hcost : (∫ a, (T a:ℝ) ∂P q) = W := hw'
      rw [← hcost,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    · have hX2 : MemLp X 2 (P q) := hz.add (memLp_const (1/2:ℝ))
      have hvar : variance X (P q) = V - (signMean μ q - 1/2)^2 :=
        (variance_add_const hz.aestronglyMeasurable (1/2)).trans hv'
      rw [← hmean,← evariance_eq_lintegral_ofReal,← ofReal_variance hX2,hvar]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))
  · rintro z ⟨Ω,ms,ν,T,X,W,V,hp,ht,hx,hw,hv,rfl,h⟩
    have hl := hp.unbiased_product μ ht hx hw hv h
    simpa [ENNReal.toReal_ofReal (mul_nonneg hv hw)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hl

end ThresholdHC.SharpConstants
end
