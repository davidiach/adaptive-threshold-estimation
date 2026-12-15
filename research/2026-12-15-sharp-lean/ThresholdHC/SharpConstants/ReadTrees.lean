import ThresholdHC.SharpConstants.CompletedAverages
import ThresholdHC.SharpConstants.Experiments

/-!
# Reading only the affordable prefixes

A one-call rule on a binary tape reports a duration and a score, both
fixed by the prefix ending at that duration. With b labels available,
the scheduler reads the first label whose call has not yet finished.
It uses exactly b flips. The unfinished call's full duration never
enters the observation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open Finset Function MeasureTheory

local notation "Tape" => ℕ → Bool
local notation "Bank" => ℕ → (ℕ → Bool)

variable {b : ℕ}

/-- A rectangular cylinder in a bank of binary tapes. -/
def readCell (n : Fin b → ℕ) (v : Bank) : Set (Bank) :=
  {ω | ∀ i : Fin b, ∀ j < n i, ω i j = v i j}

def readHeads (n : Fin b → ℕ) (v : Bank) (i : Fin b) : ℕ :=
  ∑ j ∈ range (n i), if v i j then 1 else 0

def readNext (n : Fin b → ℕ) (v : Bank) (i : Fin b) (a : Bool) : Bank :=
  update v i.val (update (v i.val) (n i) a)

theorem readCell_measurable (n : Fin b → ℕ) (v : Bank) : MeasurableSet (readCell n v) := by
  simp only [readCell, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  exact ((measurable_pi_apply j).comp (measurable_pi_apply i.val)) (measurableSet_singleton _)

theorem readCell_step (n : Fin b → ℕ) (v : Bank) (i : Fin b) (a : Bool) :
    readCell (update n i (n i+1)) (readNext n v i a) =
      readCell n v ∩ {ω | ω i (n i) = a} := by
  ext ω
  constructor
  · intro h
    constructor
    · intro l j hj
      by_cases hl : l = i
      · subst l
        simpa [readNext, hj.ne] using h i j (by simp; omega)
      · have hv : l.val ≠ i.val := fun e => hl (Fin.ext e)
        simpa [readNext, hv] using h l j (by simpa [hl])
    · simpa [readNext] using h i (n i) (by simp)
  · rintro ⟨h, ha⟩ l j hj
    change ω i (n i) = a at ha
    by_cases hl : l = i
    · subst l
      rw [update_self] at hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
      · simpa [readNext, hj'.ne] using h i j hj'
      · simpa [readNext] using ha
    · have hv : l.val ≠ i.val := fun e => hl (Fin.ext e)
      simpa [readNext, hv] using h l j (by simpa [hl] using hj)

theorem readHeads_step (n : Fin b → ℕ) (v : Bank) (i : Fin b) (a : Bool) :
    readHeads (update n i (n i+1)) (readNext n v i a) =
      update (readHeads n v) i (readHeads n v i + if a then 1 else 0) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp only [readHeads, readNext, update_self, sum_range_succ]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [update_of_ne (mem_range.mp hj).ne]
  · have hv : l.val ≠ i.val := fun e => hl (Fin.ext e)
    simp [readHeads, readNext, hl, hv]

/-- Every length actually read fits that call. A positive read on a
later label certifies completion of every earlier label. -/
def orderedReads (C : ℕ → (Tape) → ℕ) (n : Fin b → ℕ) (v : Bank) : Prop :=
  ∀ ω ∈ readCell n v, ∀ i : Fin b, n i ≤ C i (ω i) ∧
    ∀ j : Fin b, i < j → 0 < n j → n i = C i (ω i)

variable {A : Type*} (U : ℕ → (Tape) → A) {C : A → ℕ} {Z : A → ℝ}
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ i x y, (∀ j < C (U i x), x j = y j) →
      C (U i y) = C (U i x) ∧ Z (U i y) = Z (U i x))
include hc hp

theorem orderedReads_step {n : Fin b → ℕ} {v : Bank}
    (h : orderedReads (fun i x => C (U i x)) n v) (hs : (∑ i, n i) < b) :
    ∃ i : Fin b, ∀ a : Bool, orderedReads (fun i x => C (U i x)) (update n i (n i+1)) (readNext n v i a) := by
  classical
  have hv : v ∈ readCell n v := fun _ _ _ => rfl
  let S := univ.filter (fun i => n i < C (U i (v i)))
  have hs' : S.Nonempty := by
    by_contra he
    have hu (i : Fin b) : 1 ≤ n i := by
      by_contra! hi
      exact he ⟨i, mem_filter.mpr ⟨mem_univ _, hi.trans_le (hc _)⟩⟩
    have := sum_le_sum (s := univ) (fun i _ => hu i)
    simp at this
    omega
  let i := S.min' hs'
  have hi : n i < C (U i (v i)) := (mem_filter.mp (S.min'_mem hs')).2
  refine ⟨i, ?_⟩
  intro a ω hω
  rw [readCell_step] at hω
  have hω' := hω.1
  have hl : n i < C (U i (ω i)) := by
    by_contra! he
    have hh := (hp i (ω i) (v i) (fun j hj => hω' i j (hj.trans_le he))).1
    omega
  intro l
  by_cases he : l = i
  · subst l
    rw [update_self]
    refine ⟨hl, ?_⟩
    intro j hj hpos
    rw [update_of_ne hj.ne'] at hpos
    exact (hl.ne ((h ω hω' i).2 j hj hpos)).elim
  · rw [update_of_ne he]
    refine ⟨(h ω hω' l).1, ?_⟩
    intro j hj hpos
    by_cases hj' : j = i
    · subst j
      have hh : n l = C (U l (v l)) := by
        refine (h v hv l).1.eq_or_lt.resolve_right fun hu => ?_
        exact hj.not_ge (S.min'_le l (mem_filter.mpr ⟨mem_univ _, hu⟩))
      exact hh.trans (hp l (v l) (ω l) (fun j hj => (hω' l j (by omega)).symm)).1.symm
    · rw [update_of_ne hj'] at hpos
      exact (h ω hω' l).2 j hj hpos

omit hc in
private theorem readCell_done {n : Fin b → ℕ} {v : Bank} (h : orderedReads (fun i x => C (U i x)) n v)
    (hs : (∑ i, n i) = b) {ω ω' : Bank} (hω : ω ∈ readCell n v) (hω' : ω' ∈ readCell n v)
    {i : ℕ} (hi : i < completedCount (fun x => (C x : ℝ)) b (fun i => U i (ω i))) :
    C (U i (ω' i)) = C (U i (ω i)) ∧ Z (U i (ω' i)) = Z (U i (ω i)) := by
  let K := completedCount (fun x => (C x : ℝ)) b (fun i => U i (ω i))
  have hi' : i < K := hi
  have hk : K ≤ b := completedCount_le _ _ _
  let a : Fin b := ⟨i, hi.trans_le hk⟩
  have ha : n a = C (U a (ω a)) := by
    refine (h ω hω a).1.eq_or_lt.resolve_right (fun hlt => ?_)
    let f := fun j : ℕ => if j < K then C (U j (ω j)) else 0
    have hm (j : Fin b) (_ : j ∈ univ) : n j ≤ f j := by
      by_cases hj : j.val < K
      · simpa [f, hj] using (h ω hω j).1
      · have hlt' : a < j := show i < j.val from hi.trans_le (le_of_not_gt hj)
        have hz : n j = 0 := by
          by_contra! hz
          exact hlt.ne ((h ω hω a).2 j hlt' (Nat.pos_of_ne_zero hz))
        simp [hz]
    have hsum := sum_lt_sum hm ⟨a, mem_univ _, by simpa [f, a, hi'] using hlt⟩
    rw [hs, Fin.sum_univ_eq_sum_range f b, ← sum_filter,
      show (range b).filter (fun j => j < K) = range K by
        ext j; simp only [mem_filter, mem_range]; omega] at hsum
    have hfit : (∑ j ∈ range K, C (U j (ω j))) ≤ b := by
      exact_mod_cast completedCount_fits (fun x => (C x : ℝ)) b (fun i => U i (ω i))
    exact hsum.not_ge hfit
  apply hp i
  intro j hj
  have hja : j < n a := by rw [ha]; exact hj
  exact (hω a j hja).trans (hω' a j hja).symm

theorem readCell_avg {n : Fin b → ℕ} {v : Bank} (h : orderedReads (fun i x => C (U i x)) n v)
    (hs : (∑ i, n i) = b) {ω : Bank} (hω : ω ∈ readCell n v) :
    let K := fun ω : Bank => completedCount (fun x => (C x : ℝ)) b (fun i => U i (ω i))
    (∑ i ∈ range (K ω), Z (U i (ω i))) / (K ω : ℝ) = (∑ i ∈ range (K v), Z (U i (v i))) / (K v : ℝ) := by
  intro K
  have hv : v ∈ readCell n v := fun _ _ _ => rfl
  have hm (u w : Bank) (hu : u ∈ readCell n v) (hw : w ∈ readCell n v) : K u ≤ K w := by
    apply le_completedCount (C := fun x => (C x : ℝ)) (fun x => by exact_mod_cast hc x)
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (completedCount_fits (fun x => (C x : ℝ)) b (fun i => U i (u i)))
    intro i hi
    rw [(readCell_done U hp h hs hu hw (mem_range.mp hi)).1]
  have he := le_antisymm (hm ω v hω hv) (hm v ω hv hω)
  rw [he]
  congr 1
  exact sum_congr rfl fun j hj => (readCell_done U hp h hs hv hω (mem_range.mp hj)).2

end ThresholdHC.SharpConstants
end

/-! # Constructing the adaptive sampling tree of the completed estimator -/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset Function MeasureTheory

local notation "Tape" => ℕ → Bool
local notation "Bank" => ℕ → (ℕ → Bool)

variable {b : ℕ}

private theorem read_embed {m l : ℕ} {n k r : Fin b → ℕ}
    {N K : Fin m → Fin b → ℕ} {M H : Fin l → Fin b → ℕ}
    {s : Finset (Fin m)} {c : ℝ} (t : SamplingTree 1 N K r c n k s)
    (e : Fin m → Fin l) (he : Injective e) (h1 : ∀ i, M (e i) = N i)
    (h2 : ∀ i, H (e i) = K i) :
    SamplingTree 1 M H r c n k (s.image e) := by
  induction t with
  | stop r w =>
    rw [image_singleton, ← h1 w, ← h2 w]
    exact .stop r _
  | flip i hd _ _ ih ih' =>
    rw [image_union]
    exact .flip i ((disjoint_image he).mpr hd) ih ih'
  | randomize h₀ h₁ hd _ _ ih ih' =>
    rw [image_union]
    exact .randomize h₀ h₁ ((disjoint_image he).mpr hd) ih ih'

private theorem read_join {m l : ℕ} {n k r : Fin b → ℕ}
    {N K : Fin m → Fin b → ℕ} {M H : Fin l → Fin b → ℕ}
    (i : Fin b)
    (t : SamplingTree 1 N K r 1 (update n i (n i+1)) k univ)
    (u : SamplingTree 1 M H r 1 (update n i (n i+1)) (update k i (k i+1)) univ) :
    SamplingTree 1 (Fin.append N M) (Fin.append K H) (update r i (r i+1)) 1 n k univ := by
  have he : (univ : Finset (Fin (m + l))) =
      univ.image (Fin.castAdd l) ∪ univ.image (Fin.natAdd m) := by
    ext x
    induction x using Fin.addCases with
    | left i => exact iff_of_true (mem_univ _) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    | right i => exact iff_of_true (mem_univ _) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  rw [he]
  refine .flip i ?_ (read_embed t _ (Fin.castAdd_injective _ _)
      (Fin.append_left _ _) (Fin.append_left _ _))
    (read_embed u _ (Fin.natAdd_injective _ _) (Fin.append_right _ _) (Fin.append_right _ _))
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hx
  obtain ⟨h, _, eq⟩ := mem_image.mp hy
  have := congrArg Fin.val eq
  simp at this
  omega

private theorem read_split (n : Fin b → ℕ) (v : Bank) (i : Fin b) :
    let E := fun a => readCell (update n i (n i+1)) (readNext n v i a)
    readCell n v = E false ∪ E true ∧ Disjoint (E false) (E true) := by
  dsimp only
  rw [readCell_step, readCell_step]
  constructor
  · ext ω
    cases h : ω i (n i) <;> simp [h]
  · exact Set.disjoint_left.mpr fun _ h h' => Bool.false_ne_true (h.2.symm.trans h'.2)

private theorem read_remaining (n : Fin b → ℕ) (i : Fin b) (hi : n i < b) :
    let n' := update n i (n i+1)
    let r := fun j => b - n' j
    update r i (r i+1) = fun j => b - n j := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
    omega
  · simp [hj]

/-- At each stage the remaining allowances for individual labels are
b minus the number already read. The total depth can be much smaller
than the sum of these allowances. -/
theorem read_build {A : Type*} (U : ℕ → (Tape) → A) (C : A → ℕ) (Z : A → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ i x y, (∀ j < C (U i x), x j = y j) →
      C (U i y) = C (U i x) ∧ Z (U i y) = Z (U i x))
    (r : ℕ) (n : Fin b → ℕ) (v : Bank) (h : orderedReads (fun i x => C (U i x)) n v)
    (hs : (∑ i, n i) + r = b) :
    let count := fun ω : Bank => completedCount (fun x => (C x : ℝ)) b (fun i => U i (ω i))
    let avg := fun ω => (∑ i ∈ range (count ω), Z (U i (ω i))) / (count ω : ℝ)
    ∃ (m : ℕ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree 1 N K (fun i => b - n i) 1 n (readHeads n v) univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (ν : Measure (Bank)) [IsFiniteMeasure ν] (c : ℝ) (p : ℕ → ℕ → ℝ),
        (∀ (a : Fin b → ℕ) (u : Bank),
          ν.real (readCell a u) = c * ∏ i, p (a i) (readHeads a u i)) →
        ∀ g : ℝ → ℝ, IntegrableOn (fun ω => g (avg ω)) (readCell n v) ν ∧
          (∫ ω in readCell n v, g (avg ω) ∂ν) =
            ∑ w, (c * ∏ i, p (N w i) (K w i)) * g (X w) := by
  intro count avg
  induction r generalizing n v with
  | zero =>
    rw [add_zero] at hs
    refine ⟨1, fun _ => n, fun _ => readHeads n v, fun _ => avg v, ?_, fun _ => hs, ?_⟩
    · rw [show (univ : Finset (Fin 1)) = {0} by ext i; simp]
      exact SamplingTree.stop _ _
    · intro ν _ c p hν g
      have hw : Set.EqOn (fun ω => g (avg ω)) (fun _ => g (avg v)) (readCell n v) :=
        fun ω hω => congrArg g (readCell_avg U hc hp h hs hω)
      have hm := readCell_measurable n v
      constructor
      · exact (integrable_const (g (avg v))).congr (ae_restrict_of_forall_mem hm (fun ω hω => (hw hω).symm))
      · rw [setIntegral_congr_fun hm hw, setIntegral_const, smul_eq_mul, hν n v, Fin.sum_univ_one]
  | succ r ih =>
    obtain ⟨i, hi⟩ := orderedReads_step U hc hp h (by omega)
    let n' := update n i (n i+1)
    have hs' : (∑ j, n' j) + r = b := by
      have he := sum_update_of_mem (mem_univ i) n (n i)
      rw [update_eq_self] at he
      unfold n'
      rw [sum_update_of_mem (mem_univ i)]
      omega
    obtain ⟨m, N, K, X, t, hn, ht⟩ := ih n' _ (hi false) hs'
    obtain ⟨l, M, H, Y, u, hm, hu⟩ := ih n' _ (hi true) hs'
    refine ⟨m + l, Fin.append N M, Fin.append K H, Fin.append X Y, ?_, ?_, ?_⟩
    · have hlt : n i < b := by
        have := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      unfold n' at t u
      rw [readHeads_step] at t u
      simp only [Bool.false_eq_true, ite_false, add_zero, update_eq_self, ite_true] at t u
      have hj := read_join i t u
      rw [read_remaining n i hlt] at hj
      exact hj
    · intro w
      induction w using Fin.addCases with
      | left w => simpa only [Fin.append_left] using hn w
      | right w => simpa only [Fin.append_right] using hm w
    · intro ν _ c p hν g
      obtain ⟨he, hd⟩ := read_split n v i
      obtain ⟨ht1, ht2⟩ := ht ν c p hν g
      obtain ⟨hu1, hu2⟩ := hu ν c p hν g
      rw [he]
      refine ⟨ht1.union hu1, ?_⟩
      rw [setIntegral_union hd (readCell_measurable _ _) ht1 hu1, ht2, hu2, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]

/-- Product probabilities for the rectangular cylinders encountered by
the scheduler. Prefix probabilities refer to individual binary words. -/
theorem readCell_mass (P : Measure (Tape)) [IsProbabilityMeasure P] (p : ℕ → ℕ → ℝ)
    (hw : ∀ (k : ℕ) (u : Tape), P.real {x | ∀ j < k, x j = u j} =
      p k (∑ j ∈ range k, if u j then 1 else 0))
    (n : Fin b → ℕ) (v : Bank) :
    (Measure.infinitePi (fun _ : ℕ => P)).real (readCell n v) =
      ∏ i, p (n i) (readHeads n v i) := by
  let a := fun i : ℕ => if h : i < b then n ⟨i, h⟩ else 0
  let U := fun i : ℕ => {x : Tape | ∀ j < a i, x j = v i j}
  have hm (i : ℕ) (_ : i ∈ range b) : MeasurableSet (U i) := by
    simp only [U, Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j) (measurableSet_singleton _)
  have he : readCell n v = (↑(range b) : Set ℕ).pi U := by
    ext ω
    constructor
    · intro h i hi
      have hh := mem_range.mp hi
      simpa only [U, Set.mem_ofPred_eq, a, dite_eq_left hh] using h ⟨i,hh⟩
    · intro h i
      simpa only [U, Set.mem_ofPred_eq, a, dite_eq_left i.isLt] using
        h i (mem_range.mpr i.isLt)
  rw [Measure.real, he, Measure.infinitePi_pi _ hm, ENNReal.toReal_prod,
    ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  simpa only [U, Measure.real, a, dite_eq_left i.isLt, readHeads] using hw (n i) (v i)

/-- A finite hard-budget implementation. The same tree, including
its terminal scores, works simultaneously for every admissible law.
The equality for all transforms g includes the clipped squared loss. -/
theorem completed_sampling_tree (C : (Tape) → ℕ) (Z : (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ x y, (∀ j < C x, x j = y j) → C y = C x ∧ Z y = Z x)
    (b : ℕ) :
    let count := completedCount (fun x => (C x : ℝ)) b
    let avg := fun ω => (∑ i ∈ range (count ω), Z (ω i)) / (count ω : ℝ)
    ∃ (m : ℕ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree 1 N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (P : Measure (Tape)) [IsProbabilityMeasure P] (p : ℕ → ℕ → ℝ),
        (∀ (k : ℕ) (u : Tape), P.real {x | ∀ j < k, x j = u j} =
          p k (∑ j ∈ range k, if u j then 1 else 0)) →
        ∀ g : ℝ → ℝ, (∫ ω, g (avg ω) ∂Measure.infinitePi (fun _ : ℕ => P)) =
          ∑ w, (∏ i, p (N w i) (K w i)) * g (X w) := by
  intro count avg
  let v : Bank := fun _ _ => false
  have h : orderedReads (fun _ => C) (0 : Fin b → ℕ) v := by
    intro ω _ i
    simp
  obtain ⟨m, N, K, X, t, hn, ht⟩ := read_build (fun _ x => x) C Z hc (fun _ => hp) b _ _ h (by simp)
  have he : readHeads (0 : Fin b → ℕ) v = 0 := by ext; simp [readHeads]
  rw [he] at t
  refine ⟨m, N, K, X, t, hn, ?_⟩
  intro P _ p hw g
  have hu : readCell (0 : Fin b → ℕ) v = Set.univ := by ext; simp [readCell]
  have hi := (ht (Measure.infinitePi (fun _ : ℕ => P)) 1 p
    (by simpa only [one_mul] using readCell_mass (b := b) P p hw) g).2
  rw [hu, setIntegral_univ] at hi
  simpa only [one_mul] using hi

end ThresholdHC.SharpConstants
end
