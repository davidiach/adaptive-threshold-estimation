import ThresholdHC.SharpConstants.Experiments

/-!
# Countably labelled policies admit finite observed prefixes

`Realizes.hasAdaptivePrefixes` starts with a history-dependent policy,
a private seed, an output from the seed and tape, and the finite
observation law with independent hidden gaps. `Realizes.mem_prefixRiskSet`
transfers expected-work and MSE bounds. `Realizes.prefixMinimax_le`
compares the prefix minimax value with worst-case RMS, including infinite
risk. The input is a law-level specification. Identifying a specific
infinite-trajectory construction with that specification is separate.

Along a fixed binary history one needs only the equality pattern of
queried labels. The construction partitions the seed space recursively
by the next canonical action. At each leaf the output law is obtained
by restricting and normalizing the original seed measure.
-/

/-!
# Assembling finite trees from measurable cells

A node stores the measurable cells of its terminal observations.
Leaf data can include a conditional law for the output. We record
disjointness here. Exhaustion up to null sets follows from normalization.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}

abbrev Counts (M : ℕ) := Fin M → ℕ
abbrev Criterion (Ω : Type*) (M : ℕ) := Set Ω → ℝ → Counts M → Counts M → Prop

def Cover (G : Criterion Ω M) (b : Counts M) (a : ℝ) (n k : Counts M) (A : Set Ω) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (N K : Fin m → Counts M) (E : Fin m → Set Ω),
    SamplingTree p N K b a n k univ ∧
    (∀ i, E i ⊆ A ∧ MeasurableSet (E i) ∧ G (E i) (p i) (N i) (K i)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j))

private theorem embed {m l : ℕ} {n k b : Counts M}
    {N K : Fin m → Counts M} {U V : Fin l → Counts M}
    {p : Fin m → ℝ} {q : Fin l → ℝ} {s : Finset (Fin m)} {a : ℝ}
    (t : SamplingTree p N K b a n k s)
    (e : Fin m → Fin l) (he : Injective e) (h0 : ∀ i, q (e i) = p i)
    (h1 : ∀ i, U (e i) = N i) (h2 : ∀ i, V (e i) = K i) :
    SamplingTree q U V b a n k (s.image e) := by
  induction t with
  | stop r w =>
    rw [image_singleton, ← h0 w, ← h1 w, ← h2 w]
    exact .stop r _
  | flip i hd _ _ ih ih' =>
    rw [image_union]
    exact .flip i ((disjoint_image he).mpr hd) ih ih'
  | randomize h₀ h₁ hd _ _ ih ih' =>
    rw [image_union]
    exact .randomize h₀ h₁ ((disjoint_image he).mpr hd) ih ih'

variable {G : Criterion Ω M} {n k b : Counts M} {a : ℝ} {A : Set Ω}

theorem Cover.stop (hm : MeasurableSet A) (hg : G A a n k) : Cover G b a n k A := by
  refine ⟨1,fun _ => a,fun _ => n,fun _ => k,fun _ => A,?_,
    fun i => ⟨Set.Subset.rfl,hm,hg⟩,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  rw [show (univ : Finset (Fin 1)) = {0} by decide]
  exact SamplingTree.stop _ _

theorem Cover.join {b₀ b₁ n₀ n₁ k₀ k₁ : Counts M} {a₀ a₁ : ℝ} {A₀ A₁ : Set Ω}
    (left : Cover G b₀ a₀ n₀ k₀ A₀) (right : Cover G b₁ a₁ n₁ k₁ A₁)
    (hl : A₀ ⊆ A) (hr : A₁ ⊆ A) (hd : Disjoint A₀ A₁)
    (h : ∀ {m : ℕ} {p : Fin m → ℝ} {N K : Fin m → Counts M} {s t : Finset (Fin m)},
      Disjoint s t →
      SamplingTree p N K b₀ a₀ n₀ k₀ s → SamplingTree p N K b₁ a₁ n₁ k₁ t →
      SamplingTree p N K b a n k (s ∪ t)) :
    Cover G b a n k A := by
  obtain ⟨m,p,N,K,E,t,u,v⟩ := left
  obtain ⟨l,q,U,V,F,t',u',v'⟩ := right
  refine ⟨m+l,Fin.append p q,Fin.append N U,Fin.append K V,Fin.append E F,?_,?_,?_⟩
  · have he : (univ : Finset (Fin (m + l))) =
        univ.image (Fin.castAdd l) ∪ univ.image (Fin.natAdd m) := by
      ext x
      induction x using Fin.addCases with
      | left i => exact iff_of_true (mem_univ _) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
      | right i => exact iff_of_true (mem_univ _) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    rw [he]
    refine h ?_ (embed t _ (Fin.castAdd_injective _ _)
        (Fin.append_left _ _) (Fin.append_left _ _) (Fin.append_left _ _))
      (embed t' _ (Fin.natAdd_injective _ _)
        (Fin.append_right _ _) (Fin.append_right _ _) (Fin.append_right _ _))
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨z, _, eq⟩ := mem_image.mp hy
    have := congrArg Fin.val eq
    simp at this
    omega
  · intro j
    induction j using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact ⟨(u i).1.trans hl,(u i).2⟩
    | right i =>
      simp only [Fin.append_right]
      exact ⟨(u' i).1.trans hr,(u' i).2⟩
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right]
    · rename_i i j
      exact fun he => v (fun h => he (congrArg (Fin.castAdd l) h))
    · rename_i i j
      exact fun _ => hd.mono (u i).1 (u' j).1
    · rename_i i j
      exact fun _ => hd.symm.mono (u' i).1 (u j).1
    · rename_i i j
      exact fun he => v' (fun h => he (congrArg (Fin.natAdd m) h))

theorem Cover.mix {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = a)
    (D : I → Set Ω) (hD : ∀ i, D i ⊆ A) (hp : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hs : ∀ i, Cover G b (w i) n k (D i)) : Cover G b a n k A := by
  classical
  have aux (s : Finset I) (hn : s.Nonempty) :
      ∀ V : Set Ω, (∀ i ∈ s, D i ⊆ V) → Cover G b (∑ i ∈ s, w i) n k V := by
    induction s using Finset.induction_on with
    | empty => simp at hn
    | @insert i t hi ih =>
      intro V hV
      rw [sum_insert hi]
      by_cases he : t.Nonempty
      · let W := ⋃ j ∈ t, D j
        have hW : W ⊆ V := Set.iUnion_subset fun j => Set.iUnion_subset fun hj =>
          hV j (mem_insert_of_mem hj)
        have hd : Disjoint (D i) W := by
          refine Set.disjoint_left.mpr fun x h hx => ?_
          obtain ⟨j,hj,h'⟩ := Set.mem_iUnion₂.mp hx
          exact Set.disjoint_left.mp (hp (ne_of_mem_of_not_mem hj hi).symm) h h'
        refine (hs i).join (ih he W (fun j hj => Set.subset_iUnion₂ (s := fun l (_ : l ∈ t) => D l) j hj))
          (hV i (mem_insert_self _ _)) hW hd ?_
        exact fun hd l r => SamplingTree.randomize (hw i) (sum_nonneg fun j _ => hw j) hd l r
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,add_zero]
        obtain ⟨m,p,N,K,E,t,u,v⟩ := hs i
        exact ⟨m,p,N,K,E,t,fun j => ⟨(u j).1.trans (hV i (mem_insert_self _ _)),(u j).2⟩,v⟩
  rw [← ht]
  exact aux univ univ_nonempty A (fun i _ => hD i)

end ThresholdHC.SharpConstants.Bridge
end

/-!
# Canonical paths for countably labelled actions

A label's first pull is its canonical name. This naming is chosen dynamically
from the actual seed and history. No deterministic bound on the original
natural-number labels is required, even at depth one.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
variable {M n : ℕ}

abbrev Tape := ℕ → Option Bool
abbrev Policy := List Bool → Option ℕ

def hist (w : Fin n → Bool) (i : Fin n) : List Bool :=
  List.ofFn fun j : Fin i.val => w (Fin.castLE i.isLt.le j)

def Follows (p : Policy) (w : Fin n → Bool) (c : Fin n → Fin M) : Prop :=
  (∀ i, p (hist w i) ≠ none) ∧
  ∀ i j, p (hist w i) = p (hist w j) ↔ c i = c j

def reads (c : Fin n → Fin M) : Counts M := fun i =>
  ∑ j, if c j = i then 1 else 0
def heads (c : Fin n → Fin M) (w : Fin n → Bool) : Counts M := fun i =>
  ∑ j, if c j = i ∧ w j = true then 1 else 0

def Seen (w : Fin n → Bool) (t : Tape) := ∀ j : Fin n, t j.val = some (w j)

theorem reads_sum (c : Fin n → Fin M) : ∑ i, reads c i = n := by
  unfold reads
  rw [sum_comm]
  simp

theorem reads_snoc (c : Fin n → Fin M) (i : Fin M) :
    reads (Fin.snoc c i) = update (reads c) i (reads c i + 1) := by
  funext j
  simp only [reads,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  by_cases h : j = i
  · subst j
    simp
  · simp [reads,h,Ne.symm h]

theorem heads_snoc (c : Fin n → Fin M) (w : Fin n → Bool) (i : Fin M) (a : Bool) :
    heads (Fin.snoc c i) (Fin.snoc w a) =
      if a then update (heads c w) i (heads c w i + 1) else heads c w := by
  funext j
  simp only [heads,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  by_cases h : j = i
  · subst j
    cases a <;> simp [heads]
  · cases a <;> simp [heads,h,Ne.symm h]

theorem hist_snoc (w : Fin n → Bool) (a : Bool) (i : Fin n) :
    hist (Fin.snoc w a) i.castSucc = hist w i := by
  unfold hist
  apply congrArg List.ofFn
  funext j
  rw [show Fin.castLE i.castSucc.isLt.le j = (Fin.castLE i.isLt.le j).castSucc from rfl,
    Fin.snoc_castSucc]

theorem hist_last (w : Fin n → Bool) (a : Bool) :
    hist (Fin.snoc w a) (Fin.last n) = List.ofFn w := by
  unfold hist
  apply congrArg List.ofFn
  funext j
  rw [show Fin.castLE (Fin.last n).isLt.le j = (j : Fin n).castSucc from rfl,
    Fin.snoc_castSucc]

theorem seen_snoc {w : Fin n → Bool} {a : Bool} {t : Tape} :
    Seen (Fin.snoc w a) t ↔ Seen w t ∧ t n = some a := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · rintro ⟨h,h'⟩ j
    induction j using Fin.lastCases with
    | last => simpa
    | cast j => simpa using h j

def next (c : Fin n → Fin M) (h : n < M)
    (v : Fin n → Option ℕ) (u : Option ℕ) : Option (Fin M) := by
  classical
  exact if u = none then none
    else if e : ∃ j, v j = u then some (c e.choose) else some ⟨n,h⟩

def act (p : Policy) (w : Fin n → Bool) (c : Fin n → Fin M) (h : n < M) :=
  next c h (fun i => p (hist w i)) (p (List.ofFn w))

theorem act_none (p : Policy) (w : Fin n → Bool) (c : Fin n → Fin M) (h : n < M) :
    act p w c h = none ↔ p (List.ofFn w) = none := by
  unfold act next
  split_ifs <;> simp_all

theorem act_some {p : Policy} {w : Fin n → Bool} {c : Fin n → Fin M} {h : n < M}
    {i : Fin M} (hact : act p w c h = some i) (hf : Follows p w c)
    (hc : ∀ j, (c j).val ≤ j.val) :
    i.val ≤ n ∧ ∀ a : Bool, Follows p (Fin.snoc w a) (Fin.snoc c i) := by
  have hn : p (List.ofFn w) ≠ none := fun e => by
    have := (act_none p w c h).mpr e
    rw [hact] at this
    contradiction
  have eq : i.val ≤ n ∧ ∀ j, p (hist w j) = p (List.ofFn w) ↔ c j = i := by
    unfold act next at hact
    rw [ite_eq_right hn] at hact
    split at hact
    · rename_i e
      rw [← Option.some.inj hact]
      refine ⟨(hc e.choose).trans e.choose.isLt.le,fun j => ?_⟩
      exact (iff_of_eq (congrArg (fun x => p (hist w j) = x) e.choose_spec.symm)).trans
        (hf.2 j e.choose)
    · rename_i e
      rw [← Option.some.inj hact]
      exact ⟨le_rfl,fun j => iff_of_false (fun he => e ⟨j,he⟩)
        (fun he => (lt_of_le_of_lt (hc j) j.isLt).ne (congrArg Fin.val he))⟩
  refine ⟨eq.1,fun a => ⟨?_,?_⟩⟩
  · intro j
    induction j using Fin.lastCases with
    | last => simpa [hist_last] using hn
    | cast j => simpa [hist_snoc] using hf.1 j
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [hist_last,hist_snoc,Fin.snoc_castSucc,Fin.snoc_last]
    · simpa only [eq_comm] using eq.2 _
    · exact eq.2 _
    · exact hf.2 _ _

local instance : MeasurableSpace (Option ℕ) := ⊤
local instance (M : ℕ) : MeasurableSpace (Option (Fin M)) := ⊤

theorem measurable_act {R : Type*} [MeasurableSpace R] (p : R → Policy)
    (hp : ∀ xs a, MeasurableSet {r | p r xs = a})
    (w : Fin n → Bool) (c : Fin n → Fin M) (h : n < M) (a : Option (Fin M)) :
    MeasurableSet {r | act (p r) w c h = a} := by
  have hpm (xs) : Measurable (fun r => p r xs) :=
    measurable_to_countable' (hp xs)
  have hm : Measurable (fun r => ((fun i => p r (hist w i)),p r (List.ofFn w))) :=
    (Measurable.of_eval (fun j => hpm (hist w j))).prodMk (hpm _)
  exact ((measurable_of_countable (fun z : (Fin n → Option ℕ) × Option ℕ =>
    next c h z.1 z.2)).comp hm) (measurableSet_singleton a)

end ThresholdHC.SharpConstants.Bridge
end

/-!
# Grouping arbitrary seed policies by first-use labels

The cylinder hypothesis only concerns the probability of an ordered
binary word on a measurable subset of the seed space. In particular no
prior on seed types and no conditional probability kernel are required.
The output may use the whole private seed and the stopped tape.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
variable {R Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]
  {M n : ℕ}

def cell (seed : Ω → R) (tape : Ω → Tape) (A : Set R) (w : Fin n → Bool) : Set Ω :=
  {z | seed z ∈ A ∧ Seen w (tape z)}

def Valid (f : Gap → ℝ) := Measurable f ∧ ∀ d, f d ∈ Set.Icc (0:ℝ) 1

structure Observed (μ : Measure Gap) (P : Measure R) (ν : (Gap → ℝ) → Measure Ω)
    (p : R → Policy) (seed : Ω → R) (tape : Ω → Tape) (T : Ω → ℕ) (X : Ω → ℝ) : Prop where
  prob : ∀ f, Valid f → IsProbabilityMeasure (ν f)
  policy : ∀ xs a, MeasurableSet {r | p r xs = a}
  seed_meas : Measurable seed
  tape_meas : ∀ i o, MeasurableSet {z | tape z i = o}
  output_meas : Measurable X
  cylinder : ∀ (m l : ℕ) (w : Fin m → Bool) (c : Fin m → Fin l)
      (A : Set R), MeasurableSet A → (∀ r ∈ A, Follows (p r) w c) →
      ∀ f, Valid f →
      (ν f).real (cell seed tape A w) = P.real A * ∏ i, wordLaw μ f (reads c i) (heads c w i)
  work : ∀ (m : ℕ) (w : Fin m → Bool) f, Valid f →
      ∀ᵐ z ∂ν f, Seen w (tape z) → m ≤ T z
  stopped : ∀ (m : ℕ) (w : Fin m → Bool), ∃ Y : R → ℝ, Measurable Y ∧
      ∀ f, Valid f → ∀ᵐ z ∂ν f, Seen w (tape z) → p (seed z) (List.ofFn w) = none →
        T z = m ∧ X z = Y (seed z)

variable {μ : Measure Gap} {P : Measure R} {ν : (Gap → ℝ) → Measure Ω}
    {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape} {T : Ω → ℕ} {X : Ω → ℝ}

def Good (μ : Measure Gap) (ν : (Gap → ℝ) → Measure Ω)
    (T : Ω → ℕ) (X : Ω → ℝ) (M : ℕ) : Criterion Ω M := fun E a N K =>
  ∃ Y : Measure ℝ, ∀ f, Valid f →
    (∀ᵐ z ∂ν f, z ∈ E → (∑ i, (N i : ℝ)) = min (T z : ℝ) M) ∧
    (ν f).real E = a * ∏ i, wordLaw μ f (N i) (K i) ∧
    ((∑ i, (N i : ℝ)) < M → ((ν f).restrict E).map X = (ν f E) • Y)

variable (h : Observed μ P ν p seed tape T X) [IsProbabilityMeasure P]

include h

omit [IsProbabilityMeasure P] in
theorem cell_measurable (w : Fin n → Bool) {A : Set R} (ha : MeasurableSet A) :
    MeasurableSet (cell seed tape A w) := by
  have hw : MeasurableSet {z | Seen w (tape z)} := by
    simp only [Seen,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => h.tape_meas i _
  exact (h.seed_meas ha).inter hw

theorem observed_output (w : Fin n → Bool) (c : Fin n → Fin M) {A : Set R}
    (ha : MeasurableSet A) (hf : ∀ r ∈ A, Follows (p r) w c)
    (Y : R → ℝ) (hy : Measurable Y) (f : Gap → ℝ) (hv : Valid f)
    (he : ∀ᵐ z ∂ν f, z ∈ cell seed tape A w → X z = Y (seed z)) :
    ((ν f).restrict (cell seed tape A w)).map X =
      ν f (cell seed tape A w) • ((P A)⁻¹ • (P.restrict A).map Y) := by
  have := h.prob f hv
  ext s hs
  have hs' := ha.inter (hy hs)
  rw [Measure.map_apply h.output_meas hs,Measure.restrict_apply (h.output_meas hs),
    Measure.smul_apply,Measure.smul_apply,Measure.map_apply hy hs,Measure.restrict_apply (hy hs),
    smul_eq_mul,smul_eq_mul]
  have hae : X ⁻¹' s ∩ cell seed tape A w =ᵐ[ν f] cell seed tape (A ∩ Y ⁻¹' s) w := by
    filter_upwards [he] with z hz
    change (X z ∈ s ∧ seed z ∈ A ∧ Seen w (tape z)) = ((seed z ∈ A ∧ Y (seed z) ∈ s) ∧ Seen w (tape z))
    apply propext
    constructor
    · exact fun hz' => ⟨⟨hz'.2.1, hz hz'.2 ▸ hz'.1⟩,hz'.2.2⟩
    · exact fun hz' => ⟨(hz ⟨hz'.1.1,hz'.2⟩).symm ▸ hz'.1.2,hz'.1.1,hz'.2⟩
  rw [measure_congr hae,Set.inter_comm (Y ⁻¹' s) A]
  have hsub : A ∩ Y ⁻¹' s ⊆ A := Set.inter_subset_left
  by_cases h0 : P A = 0
  · have hs0 := measure_mono_null hsub h0
    rw [hs0, mul_zero,mul_zero]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    rw [h.cylinder n M w c _ hs' (fun r hr => hf r hr.1) f hv,
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hs0,zero_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _)
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0) (measure_ne_top _ _)))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (ν f).real _ = (ν f).real _ * ((P.real A)⁻¹ * P.real _)
  rw [h.cylinder n M w c _ hs' (fun r hr => hf r hr.1) f hv,h.cylinder n M w c A ha hf f hv]
  have hp0 : P.real A ≠ 0 := fun e => h0 ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp e)
  field_simp

theorem observed_leaf (w : Fin n → Bool) (c : Fin n → Fin M) {A : Set R}
    (ha : MeasurableSet A) (hf : ∀ r ∈ A, Follows (p r) w c)
    (ht : n = M ∨ (n < M ∧ ∀ r ∈ A, p r (List.ofFn w) = none)) :
    Cover (Good μ ν T X M) (fun j => M - reads c j) (P.real A)
      (reads c) (heads c w) (cell seed tape A w) := by
  refine Cover.stop (cell_measurable h w ha) ?_
  have hsum : (∑ i, (reads c i : ℝ)) = n := by exact_mod_cast reads_sum c
  obtain ⟨Y,hy,hout⟩ := h.stopped n w
  refine ⟨(P A)⁻¹ • (P.restrict A).map Y, fun f hv => ⟨?_,h.cylinder n M w c A ha hf f hv,?_⟩⟩
  · filter_upwards [h.work n w f hv,hout f hv] with z hz hz'
    intro he
    rw [hsum]
    rcases ht with hM|⟨hM,hstop⟩
    · rw [← hM,min_eq_right (by exact_mod_cast hz he.2)]
    · rw [(hz' he.2 (hstop _ he.1)).1,min_eq_left (by exact_mod_cast hM.le)]
  · rw [hsum]
    intro hlt
    have hs := (ht.resolve_left (by rintro rfl; exact lt_irrefl _ hlt)).2
    apply observed_output h w c ha hf Y hy f hv
    filter_upwards [hout f hv] with z hz
    exact fun he => (hz he.2 (hs _ he.1)).2

end ThresholdHC.SharpConstants.Bridge
end

/-! # Recursive construction over all branches, including empty seed cells -/
noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
open ThresholdHC.Tier6 (Gap)
variable {R Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]
  {M n : ℕ}

private theorem remaining (c : Fin n → Fin M) (i : Fin M) (hn : n < M) :
    let b := fun j => M - reads (Fin.snoc c i) j
    update b i (b i + 1) = fun j => M - reads c j := by
  have hi : reads c i ≤ n := (single_le_sum (f := reads c) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans_eq (reads_sum c)
  dsimp only
  funext j
  by_cases hj : j = i
  · subst j
    simp only [reads_snoc,update_self]
    omega
  · simp [reads_snoc,hj]

variable {μ : Measure Gap} {P : Measure R} {ν : (Gap → ℝ) → Measure Ω}
    {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape} {T : Ω → ℕ} {X : Ω → ℝ}
    (h : Observed μ P ν p seed tape T X) [IsProbabilityMeasure P]
include h

theorem observed_cover (r : ℕ) {n : ℕ} (w : Fin n → Bool) (c : Fin n → Fin M)
    (hc : ∀ j, (c j).val ≤ j.val) (hr : n + r = M)
    {A : Set R} (ha : MeasurableSet A) (hf : ∀ x ∈ A, Follows (p x) w c) :
    Cover (Good μ ν T X M) (fun j => M - reads c j) (P.real A)
      (reads c) (heads c w) (cell seed tape A w) := by
  classical
  induction r generalizing n A with
  | zero => exact observed_leaf h w c ha hf (.inl (by omega))
  | succ r ih =>
    have hn : n < M := by omega
    let B : Option (Fin M) → Set R := fun a => A ∩ {x | act (p x) w c hn = a}
    have hm (a) : MeasurableSet (B a) := ha.inter (measurable_act p h.policy w c hn a)
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) :=
      fun i j he => Set.disjoint_left.mpr fun _ hi hj => he (hi.2.symm.trans hj.2)
    have ht : ∑ i, P.real (B i) = P.real A := by
      rw [← measureReal_iUnion_fintype hd hm]
      congr 1
      ext x
      simp [B]
    refine Cover.mix (fun a => P.real (B a)) (fun _ => measureReal_nonneg) ht
      (fun a => cell seed tape (B a) w) (fun _ _ hz => ⟨hz.1.1,hz.2⟩)
      (fun i j he => Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp (hd he) hi.1 hj.1) ?_
    intro a
    cases a with
    | none =>
      exact observed_leaf h w c (hm none) (fun x hx => hf x hx.1) (.inr
        ⟨hn, fun x hx => (act_none _ w c hn).mp hx.2⟩)
    | some j =>
      let i : Fin M := if j.val ≤ n then j else ⟨n,hn⟩
      have hi : i.val ≤ n := by unfold i; split <;> simp_all only [le_refl]
      let c' : Fin (n+1) → Fin M := Fin.snoc c i
      have hc' : ∀ k, (c' k).val ≤ k.val := by
        intro k
        induction k using Fin.lastCases with
        | last => simpa [c'] using hi
        | cast k => simpa [c'] using hc k
      have sub (a : Bool) : cell seed tape (B (some j)) (Fin.snoc w a) ⊆
          cell seed tape (B (some j)) w :=
        fun z hz => ⟨hz.1,(seen_snoc.mp hz.2).1⟩
      have disj : Disjoint (cell seed tape (B (some j)) (Fin.snoc w false))
          (cell seed tape (B (some j)) (Fin.snoc w true)) := by
        refine Set.disjoint_left.mpr fun z hz hz' => ?_
        exact Bool.false_ne_true (Option.some.inj ((seen_snoc.mp hz.2).2.symm.trans
          (seen_snoc.mp hz'.2).2))
      have child (a : Bool) := ih (Fin.snoc w a) c' hc' (by omega) (hm (some j))
        (fun x hx => by
          have ht := act_some (i := j) (p := p x) (h := hn) hx.2 (hf x hx.1) hc
          simpa [c',i,ht.1] using ht.2 a)
      refine (child false).join (child true) (sub false) (sub true) disj ?_
      intro m q N K l u d t t'
      rw [← remaining c i hn,reads_snoc]
      have h₀ : reads c' = update (reads c) i (reads c i + 1) := reads_snoc _ _
      have h₁ : heads c' (Fin.snoc w false) = heads c w := by simp [c',heads_snoc]
      have h₂ : heads c' (Fin.snoc w true) = update (heads c w) i (heads c w i + 1) :=
        by simp [c',heads_snoc]
      exact SamplingTree.flip i d (by rw [h₁,h₀] at t; exact t) (by rw [h₂,h₀] at t'; exact t')

theorem observed_root (M : ℕ) :
    Cover (Good μ ν T X M) (fun _ => M) 1 0 0 Set.univ := by
  have h0 := observed_cover h M (n := 0) Fin.elim0 (M := M) Fin.elim0
    (fun j => j.elim0) (by omega) MeasurableSet.univ
    (fun x _ => ⟨fun i => i.elim0,fun i => i.elim0⟩)
  have h1 : reads (M := M) (n := 0) Fin.elim0 = 0 := by funext i; simp [reads]
  have h2 : heads (M := M) (n := 0) Fin.elim0 Fin.elim0 = 0 := by funext i; simp [heads]
  simpa [cell,Seen,h1,h2] using h0

end ThresholdHC.SharpConstants.Bridge
end

/-!
# Every measurable policy with the observed word likelihood has finite prefixes

An arbitrary seed can choose from infinitely many distinct natural-number
labels, but there are finitely many equality patterns along each branch.
The same representation works for all sign laws. It also recovers the
output law on completed branches, without conditioning on a single seed.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
open ThresholdHC.Tier6 (Gap)
variable {R Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]

private theorem classifier {m : ℕ} [Nonempty (Fin m)] (E : Fin m → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (fun i j => Disjoint (E i) (E j))) :
    ∃ leaf : Ω → Fin m, Measurable leaf ∧ ∀ z i, z ∈ E i → leaf z = i := by
  classical
  let d := Classical.arbitrary (Fin m)
  let L : Ω → Fin m := fun z => if h : ∃ i, z ∈ E i then h.choose else d
  have he (z i) (hz : z ∈ E i) : L z = i := by
    have hu : ∃ j, z ∈ E j := ⟨i,hz⟩
    rw [show L z = hu.choose from dite_eq_left hu]
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) hu.choose_spec hz
  refine ⟨L,measurable_to_countable' (fun i => ?_),he⟩
  have hh : {z | L z = i} = E i ∪ ((⋃ j, E j)ᶜ ∩ {z | d = i}) := by
    ext z
    constructor
    · intro hz
      change L z = i at hz
      by_cases hw : ∃ j, z ∈ E j
      · exact Or.inl (by rw [← hz,show L z = hw.choose from dite_eq_left hw]; exact hw.choose_spec)
      · exact Or.inr ⟨fun h => hw (Set.mem_iUnion.mp h),by simpa [L,hw] using hz⟩
    · rintro (hz|⟨hz,hzi⟩)
      · exact he z i hz
      · have hu : ¬∃ j, z ∈ E j := fun h => hz (Set.mem_iUnion.mpr h)
        exact (show L z = d from dite_eq_right hu).trans hzi
  change MeasurableSet {z | L z = i}
  rw [hh]
  exact (hm i).union ((MeasurableSet.iUnion hm).compl.inter (by by_cases hi : d = i <;> simp [hi]))

theorem Observed.hasAdaptivePrefixes {μ : Measure Gap} [IsProbabilityMeasure μ]
    {P : Measure R} [IsProbabilityMeasure P] {ν : (Gap → ℝ) → Measure Ω}
    {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape} {T : Ω → ℕ} {X : Ω → ℝ}
    (h : Observed μ P ν p seed tape T X) :
    HasAdaptivePrefixes μ ν T X := by
  classical
  intro M _
  obtain ⟨m,q,N,K,E,t,hs,hd⟩ := observed_root h M
  have hn : Nonempty (Fin m) := by
    by_contra! h₀
    have : IsEmpty (Fin m) := h₀
    have hh := t.normalized (fun n _ => (1/2)^n) (by simp)
      (fun n _ _ => by rw [pow_succ]; ring)
    simp at hh
  have hm (i) := (hs i).2.1
  obtain ⟨leaf,hl,he⟩ := classifier E hm hd
  choose Y hY using (fun i => (hs i).2.2)
  refine ⟨m,M,q,N,K,fun _ => M,leaf,Y,t,hl,?_⟩
  intro f hf hv C
  have hvalid : Valid f := ⟨hf,hv⟩
  have := h.prob f hvalid
  have hfull : ∀ᵐ z ∂ν f, z ∈ ⋃ i, E i := by
    rw [ae_iff]
    change ν f (⋃ i, E i)ᶜ = 0
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _),measureReal_compl (MeasurableSet.iUnion hm),
      measureReal_iUnion_fintype hd hm]
    simp_rw [fun i => (hY i f hvalid).2.1]
    have hword := wordLaw_valid μ hf hv
    rw [t.normalized _ hword.1 hword.2.2]
    simp
  constructor
  · have hh := ae_all_iff.mpr (fun i => (hY i f hvalid).1)
    filter_upwards [hfull,hh] with z hz hw
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    rw [he z i hi]
    exact hw i hi
  · intro i A
    have ha : A =ᵐ[ν f] E i := by
      filter_upwards [hfull] with z hz
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
      exact propext ⟨fun hzi => (he z j hj).symm.trans hzi ▸ hj,he z i⟩
    rw [Measure.restrict_congr_set ha, measureReal_congr ha, measure_congr ha]
    exact (hY i f hvalid).2

end ThresholdHC.SharpConstants.Bridge
end

/-!
# Natural labels and padded process tapes

The policy uses the private seed and the list of previous binary outcomes.
Its output reads the private seed and the tape padded with `none` after
stopping. The work is the supremum of the numbers of genuine observations
in the finite prefixes, as in the countable-coin process model.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Bridge
open Function Finset MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
variable {M n : ℕ}

def history (t : Tape) (m : ℕ) : List Bool :=
  (List.ofFn fun i : Fin m => t i.val).filterMap id

def total (t : Tape) : ℝ≥0∞ :=
  ⨆ m : ℕ, ENNReal.ofReal ((univ.filter fun i : Fin m => (t i.val).isSome = true).card : ℝ)

def duration (t : Tape) : ℕ := ⌊(total t).toReal⌋₊

def padded (w : Fin n → Bool) : Tape :=
  fun i => if h : i < n then some (w ⟨i,h⟩) else none

theorem Seen.le_total {w : Fin n → Bool} {t : Tape} (hs : Seen w t) :
    (n : ℝ≥0∞) ≤ total t := by
  apply le_iSup_of_le n
  simp [show ∀ i : Fin n, t i.val = some (w i) from hs]

theorem Seen.le_duration {w : Fin n → Bool} {t : Tape} (hs : Seen w t) (ht : total t ≠ ∞) :
    n ≤ duration t := by
  apply Nat.le_floor
  simpa using ENNReal.toReal_mono ht hs.le_total

theorem duration_padded (w : Fin n → Bool) : duration (padded w) = n := by
  have hs : Seen w (padded w) := fun j => by simp [padded]
  have he : total (padded w) = n := by
    refine le_antisymm (iSup_le fun m => ?_) hs.le_total
    let s := univ.filter fun i : Fin m => (padded w i.val).isSome = true
    have hsub : s.image Fin.val ⊆ range n := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have h := (mem_filter.mp hj).2
      by_contra hn
      simp [padded,show ¬j.val < n from mt mem_range.mpr hn] at h
    have hc : s.card ≤ n := by
      simpa [card_image_of_injective _ Fin.val_injective] using card_le_card hsub
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast hc
  simp [duration,he]

theorem Seen.eq_padded {w : Fin n → Bool} {t : Tape} (hs : Seen w t) {p : Policy}
    (hv : ∀ i, (t i).isSome = (p (history t i)).isSome) (hp : p (List.ofFn w) = none) :
    t = padded w := by
  have he (j) (hj : n ≤ j) : history t j = List.ofFn w := by
    induction j, hj using Nat.le_induction with
    | base =>
      have hw : (fun i : Fin n => t i.val) = some ∘ w := funext hs
      rw [history,hw,← List.map_ofFn]
      simp [List.filterMap_map]
    | succ j _ ih =>
      have ht : t j = none := by
        have h := hv j
        rw [ih,hp] at h
        simpa using h
      rw [history,List.ofFn_succ']
      simpa [ht,history] using ih
  funext j
  unfold padded
  split
  · rename_i h
    exact hs ⟨j,h⟩
  · rename_i h
    have h' := hv j
    rw [he j (le_of_not_gt h),hp] at h'
    simpa using h'

/-- Likelihood for a binary prefix, indexed by the original natural-number labels.
Only evaluated for policies querying a coin at every step of this prefix. -/
def pathLikelihood (μ : Measure Gap) (f : Gap → ℝ) (p : Policy) (w : Fin n → Bool) : ℝ :=
  let a := fun i => (p (hist w i)).getD 0
  ∏ j ∈ univ.image a, wordLaw μ f
    (∑ i, if a i = j then 1 else 0) (∑ i, if a i = j ∧ w i = true then 1 else 0)

/-- The probability of a particular sequence of observations of one
label, conditional on its unobserved gap and averaged over its sign. -/
def mixture (f : Gap → ℝ) (N K : ℕ) (d : Gap) : ℝ :=
  f d*((1/2+(d:ℝ))^K * (1/2-(d:ℝ))^(N-K)) +
    (1-f d)*((1/2-(d:ℝ))^K * (1/2+(d:ℝ))^(N-K))

/-- The seed determines the queried labels along a fixed word. The
private output and the policy never receive the sequence of gaps. -/
def hiddenLikelihood (f : Gap → ℝ) (p : Policy) (w : Fin n → Bool) (g : ℕ → Gap) : ℝ :=
  let a := fun i => (p (hist w i)).getD 0
  ∏ j ∈ univ.image a, mixture f
    (∑ i, if a i = j then 1 else 0) (∑ i, if a i = j ∧ w i = true then 1 else 0) (g j)

private theorem independent_product (μ : Measure Gap) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (k : ℕ → Gap → ℝ) (hk : ∀ i, Measurable (k i)) :
    (∫ g, ∏ i ∈ s, k i (g i) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      ∏ i ∈ s, ∫ d, k i d ∂μ := by
  let F : (s → Gap) → ℝ := fun g => ∏ i : s, k i.val (g i)
  have hm : Measurable F := by
    exact Finset.measurable_prod (f := fun i : s => fun g : s → Gap => k i.val (g i)) univ
      fun i _ => (hk i.val).comp (measurable_pi_apply i)
  have he (g : ℕ → Gap) : (∏ i ∈ s, k i (g i)) = F (s.restrict g) :=
    (prod_coe_sort s (fun i => k i (g i))).symm
  simp_rw [he]
  rw [integral_restrict_infinitePi (fun _ : ℕ => μ) (s := s) (f := F) hm.aestronglyMeasurable]
  unfold F
  rw [integral_fintype_prod_eq_prod (fun i : s => k i.val)]
  exact prod_coe_sort s (fun i => ∫ d, k i d ∂μ)

theorem integral_hiddenLikelihood (μ : Measure Gap) [IsProbabilityMeasure μ]
    {f : Gap → ℝ} (hf : Measurable f) (p : Policy) (w : Fin n → Bool) :
    (∫ g, hiddenLikelihood f p w g ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      pathLikelihood μ f p w := by
  let a := fun i => (p (hist w i)).getD 0
  let k := fun j => mixture f
    (∑ i, if a i = j then 1 else 0) (∑ i, if a i = j ∧ w i = true then 1 else 0)
  have hm (j) : Measurable (k j) := by
    unfold k mixture
    fun_prop
  exact independent_product μ (univ.image a) k hm

theorem Follows.likelihood {μ : Measure Gap} {f : Gap → ℝ}
    (h0 : wordLaw μ f 0 0 = 1) {w : Fin n → Bool} {c : Fin n → Fin M}
    {p : Policy} (hf : Follows p w c) :
    pathLikelihood μ f p w = ∏ j, wordLaw μ f (reads c j) (heads c w j) := by
  let a := fun i => (p (hist w i)).getD 0
  have ha (i) : p (hist w i) = some (a i) := by
    have := hf.1 i
    unfold a
    cases h : p (hist w i) <;> simp_all
  have he (i j) : a i = a j ↔ c i = c j := by
    simpa only [ha i,ha j,Option.some.injEq] using hf.2 i j
  have hone (j : Fin M) (_ : j ∈ univ) (hj : j ∉ univ.image c) :
      wordLaw μ f (reads c j) (heads c w j) = 1 := by
    have hne (i) : c i ≠ j := fun e => hj (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simpa [reads,heads,hne] using h0
  rw [← prod_subset (subset_univ (univ.image c)) hone]
  have hg (j : ℕ) (hj : j ∈ univ.image a) : ∃ i, a i = j := by
    obtain ⟨i,_,hi⟩ := mem_image.mp hj
    exact ⟨i,hi⟩
  apply prod_bij (fun j hj => c (hg j hj).choose)
  · exact fun j _ => mem_image_of_mem _ (mem_univ _)
  · intro j hj k hk heq
    exact (hg j hj).choose_spec.symm.trans (((he _ _).mpr heq).trans (hg k hk).choose_spec)
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have hi := mem_image_of_mem a (mem_univ i)
    exact ⟨a i,hi,(he _ _).mp (hg _ hi).choose_spec⟩
  · intro j hj
    have hiff (i) : a i = j ↔ c i = c (hg j hj).choose := by
      rw [← he,(hg j hj).choose_spec]
    change wordLaw μ f (∑ i, if a i = j then 1 else 0)
      (∑ i, if a i = j ∧ w i = true then 1 else 0) = _
    unfold reads heads
    congr 1
    · exact sum_congr rfl fun i _ => ite_cond_congr (propext (hiff i))
    · exact sum_congr rfl fun i _ => ite_cond_congr (propext (and_congr_left' (hiff i)))

local instance : MeasurableSpace (Option Bool) := ⊤

variable {R Ω : Type*} [MeasurableSpace R] [MeasurableSpace Ω]

/-- Observable finite laws for a countably labelled process. The law of
a specific binary word averages the per-label sign mixtures over the
private seed and an independent sequence of hidden gaps. This uses the original policy, with no bound on its labels
and no canonical numbering. -/
structure Realizes (μ : Measure Gap) [IsProbabilityMeasure μ] (P : Measure R) (ν : (Gap → ℝ) → Measure Ω)
    (p : R → Policy) (seed : Ω → R) (tape : Ω → Tape) : Prop where
  prob : ∀ f, Valid f → IsProbabilityMeasure (ν f)
  policy : ∀ xs a, MeasurableSet {r | p r xs = a}
  seed_meas : Measurable seed
  tape_meas : Measurable tape
  step : ∀ f, Valid f → ∀ᵐ z ∂ν f, ∀ i,
    (tape z i).isSome = (p (seed z) (history (tape z) i)).isSome
  prefix_law : ∀ (m : ℕ) (w : Fin m → Bool) (A : Set R),
    MeasurableSet A → (∀ r ∈ A, ∀ i, p r (hist w i) ≠ none) →
    ∀ f, Valid f →
    (ν f).real (cell seed tape A w) = ∫ r in A, (∫ g, hiddenLikelihood f (p r) w g ∂Measure.infinitePi (fun _ : ℕ => μ)) ∂P

theorem Realizes.hasAdaptivePrefixes {μ : Measure Gap} [IsProbabilityMeasure μ]
    {P : Measure R} [IsProbabilityMeasure P] {ν : (Gap → ℝ) → Measure Ω}
    {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape}
    (h : Realizes μ P ν p seed tape) (out : R × Tape → ℝ) (ho : Measurable out)
    (hfin : ∀ f, Valid f → ∀ᵐ z ∂ν f, total (tape z) ≠ ∞) :
    HasAdaptivePrefixes μ ν (fun z => duration (tape z)) (fun z => out (seed z,tape z)) := by
  apply Observed.hasAdaptivePrefixes (P := P) (p := p) (seed := seed) (tape := tape)
  refine ⟨h.prob,h.policy,h.seed_meas,fun i a => ?_,ho.comp (h.seed_meas.prodMk h.tape_meas),
    ?_,?_,?_⟩
  · exact ((measurable_pi_apply i).comp h.tape_meas) (measurableSet_singleton a)
  · intro m l w c A ha hf f hv
    rw [h.prefix_law m w A ha (fun r hr => (hf r hr).1) f hv]
    simp_rw [integral_hiddenLikelihood μ hv.1]
    have h0 := (wordLaw_valid μ hv.1 hv.2).1
    rw [setIntegral_congr_fun ha (g := fun _ => ∏ i, wordLaw μ f (reads c i) (heads c w i))
      (fun r hr => (hf r hr).likelihood h0),setIntegral_const,smul_eq_mul]
  · intro m w f hv
    filter_upwards [hfin f hv] with z hz
    exact fun hs => hs.le_duration hz
  · intro m w
    refine ⟨fun r => out (r,padded w),ho.comp (measurable_id.prodMk measurable_const),?_⟩
    intro f hv
    filter_upwards [h.step f hv] with z hz
    intro hs hp
    rw [hs.eq_padded hz hp]
    exact ⟨duration_padded w,rfl⟩

theorem measurable_total : Measurable total := by
  apply Measurable.iSup
  intro m
  have hm : Measurable (fun t : Tape => fun i : Fin m => t i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact ((measurable_of_countable (fun x : Fin m → Option Bool =>
    ((univ.filter fun i => (x i).isSome = true).card : ℝ))).comp hm).ennreal_ofReal

/-- A uniform expected-work bound and finite MSE bound transfer to the
prefix risk set. Only the expected number of actual pulls is charged. -/
theorem Realizes.mem_prefixRiskSet {R Ω : Type} [MeasurableSpace R] [MeasurableSpace Ω]
    {μ : Measure Gap} [IsProbabilityMeasure μ]
    {P : Measure R} [IsProbabilityMeasure P] {ν : (Gap → ℝ) → Measure Ω}
    {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape}
    (h : Realizes μ P ν p seed tape) (out : R × Tape → ℝ) (ho : Measurable out)
    {B U : ℝ} (hu : 0 ≤ U)
    (hw : ∀ f, Valid f → (∫⁻ z, total (tape z) ∂ν f) ≤ ENNReal.ofReal B)
    (hr : ∀ f, Valid f →
      (∫⁻ z, ENNReal.ofReal ((out (seed z,tape z)-Tier6.signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal U) :
    U ∈ prefixRiskSet μ B := by
  have hm := measurable_total.comp h.tape_meas
  have hf (f) (hv : Valid f) : ∀ᵐ z ∂ν f, total (tape z) ≠ ∞ :=
    (ae_lt_top hm (lt_of_le_of_lt (hw f hv) ENNReal.ofReal_lt_top).ne).mono fun _ hz => hz.ne
  refine ⟨hu,Ω,_,ν,_,_,h.hasAdaptivePrefixes out ho hf,hm.ennreal_toReal.nat_floor,
    ho.comp (h.seed_meas.prodMk h.tape_meas),fun f h₀ h₁ => ?_⟩
  have hv : Valid f := ⟨h₀,h₁⟩
  refine ⟨h.prob f hv,le_trans (lintegral_mono fun z => ?_) (hw f hv),hr f hv⟩
  exact (ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

/-- Worst-case RMS for an arbitrary observed process. The supremum
retains infinite risk, and the index runs over every measurable sign law. -/
def worstRMS (μ : Measure Gap) (ν : (Gap → ℝ) → Measure Ω) (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ f : {f : Gap → ℝ // Valid f},
    (∫⁻ z, ENNReal.ofReal ((X z-Tier6.signMean μ f.val)^2) ∂ν f.val) ^ (1/2 : ℝ)

theorem Realizes.prefixMinimax_le {R Ω : Type} [MeasurableSpace R] [MeasurableSpace Ω]
    {μ : Measure Gap} [IsProbabilityMeasure μ] {P : Measure R} [IsProbabilityMeasure P]
    {ν : (Gap → ℝ) → Measure Ω} {p : R → Policy} {seed : Ω → R} {tape : Ω → Tape}
    (h : Realizes μ P ν p seed tape) (out : R × Tape → ℝ) (ho : Measurable out)
    {B : ℝ} (hw : ∀ f, Valid f → (∫⁻ z, total (tape z) ∂ν f) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (prefixMinimax μ B) ≤ worstRMS μ ν (fun z => out (seed z,tape z)) := by
  let X := fun z => out (seed z,tape z)
  let W := worstRMS μ ν X
  by_cases hinf : W = ∞
  · exact le_top.trans_eq hinf.symm
  have hU : W.toReal^2 ∈ prefixRiskSet μ B := by
    refine h.mem_prefixRiskSet out ho (sq_nonneg _) hw ?_
    intro f hv
    let loss := ∫⁻ z, ENNReal.ofReal ((X z-Tier6.signMean μ f)^2) ∂ν f
    have hl : loss ^ (1/2 : ℝ) ≤ W := le_iSup (fun g : {f : Gap → ℝ // Valid f} =>
      (∫⁻ z, ENNReal.ofReal ((X z-Tier6.signMean μ g.val)^2) ∂ν g.val) ^ (1/2 : ℝ)) ⟨f,hv⟩
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hinf]
    have eq : (loss ^ (1/2 : ℝ)) ^ 2 = loss := by
      simpa only [Nat.cast_ofNat,one_div] using
        ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) loss
    exact eq.ge.trans (pow_le_pow_left₀ zero_le hl 2)
  have hb : BddBelow (prefixRiskSet μ B) := ⟨0,fun _ hu => hu.1⟩
  have hle := Real.sqrt_le_sqrt (csInf_le hb hU)
  rw [Real.sqrt_sq ENNReal.toReal_nonneg] at hle
  exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le

end ThresholdHC.SharpConstants.Bridge
end
