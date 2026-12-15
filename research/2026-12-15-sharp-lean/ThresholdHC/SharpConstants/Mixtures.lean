import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.ReadTrees

/-!
# Finite mixtures of sampling trees

Rescaling a whole subtree multiplies every terminal seed weight. Disjoint
union of leaf sets then implements finite lotteries, preserving the cap
on every branch.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset Function

variable {b : ℕ}

theorem SamplingTree.rescale_embed {m l : ℕ} {n k r : Fin b → ℕ}
    {N K : Fin m → Fin b → ℕ} {M H : Fin l → Fin b → ℕ}
    {s : Finset (Fin m)} {c : ℝ} {q : Fin m → ℝ} {Q : Fin l → ℝ}
    (t : SamplingTree q N K r c n k s)
    (e : Fin m → Fin l) (he : Injective e) (h1 : ∀ i, M (e i) = N i)
    (h2 : ∀ i, H (e i) = K i) {a : ℝ} (ha : 0 ≤ a) (hq : ∀ i, Q (e i) = a * q i) :
    SamplingTree Q M H r (a*c) n k (s.image e) := by
  induction t with
  | stop r w =>
    rw [image_singleton, ← h1 w, ← h2 w, ← hq w]
    exact .stop r _
  | flip i hd _ _ ih ih' =>
    rw [image_union]
    exact .flip i ((disjoint_image he).mpr hd) ih ih'
  | randomize h₀ h₁ hd _ _ ih ih' =>
    rw [image_union, mul_add]
    exact .randomize (mul_nonneg ha h₀) (mul_nonneg ha h₁) ((disjoint_image he).mpr hd) ih ih'

private theorem seed_join {m l : ℕ} {r : Fin b → ℕ}
    {N K : Fin m → Fin b → ℕ} {M H : Fin l → Fin b → ℕ}
    {q : Fin m → ℝ} {Q : Fin l → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (t : SamplingTree q N K r c 0 0 univ)
    (u : SamplingTree Q M H r d 0 0 univ) :
    SamplingTree (Fin.append q Q) (Fin.append N M) (Fin.append K H) r (c+d) 0 0 univ := by
  have he : (univ : Finset (Fin (m + l))) =
      univ.image (Fin.castAdd l) ∪ univ.image (Fin.natAdd m) := by
    ext x
    induction x using Fin.addCases with
    | left i => exact iff_of_true (mem_univ _) (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
    | right i => exact iff_of_true (mem_univ _) (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  rw [he]
  refine .randomize hc hd ?_ ?_ ?_
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨h, _, eq⟩ := mem_image.mp hy
    have := congrArg Fin.val eq
    simp at this
    omega
  · simpa only [one_mul] using t.rescale_embed (Q := Fin.append q Q)
      (M := Fin.append N M) (H := Fin.append K H) _ (Fin.castAdd_injective _ _)
      (Fin.append_left _ _) (Fin.append_left _ _) zero_le_one (by simp)
  · simpa only [one_mul] using u.rescale_embed (Q := Fin.append q Q)
      (M := Fin.append N M) (H := Fin.append K H) _ (Fin.natAdd_injective _ _)
      (Fin.append_right _ _) (Fin.append_right _ _) zero_le_one (by simp)

/-- The test index i may specify both the law and the terminal statistic. -/
theorem weighted_tree_mix {S I : Type*}
    (p : I → ℕ → ℕ → ℝ) (g : I → ℝ → ℝ) (F : S → I → ℝ)
    (c : S → ℝ) (hc : ∀ s, 0 ≤ c s)
    (h : ∀ s, ∃ (m : ℕ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree 1 N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ j, N w j) = b) ∧
      ∀ i, F s i = ∑ w, (c s * ∏ j, p i (N w j) (K w j)) * g i (X w))
    (u : Finset S) (hu : u.Nonempty) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree q N K (fun _ => b) (∑ s ∈ u, c s) 0 0 univ ∧
      (∀ w, (∑ j, N w j) = b) ∧
      ∀ i, (∑ s ∈ u, F s i) = ∑ w, (q w * ∏ j, p i (N w j) (K w j)) * g i (X w) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact (not_nonempty_empty hu).elim
  | @insert s u hs ih =>
    obtain ⟨m, N, K, X, t, hn, ht⟩ := h s
    have ts : SamplingTree (fun _ => c s) N K (fun _ => b) (c s) 0 0 univ := by
      simpa only [mul_one, image_id] using t.rescale_embed (Q := fun _ => c s) (M := N)
        (H := K) id injective_id (fun _ => rfl) (fun _ => rfl) (hc s) (by simp)
    rcases u.eq_empty_or_nonempty with h0|h1
    · subst u
      simp only [insert_empty_eq, sum_singleton]
      exact ⟨m, fun _ => c s, N, K, X, ts, hn, ht⟩
    obtain ⟨l, q, M, H, Y, t', hn', ht'⟩ := ih h1
    refine ⟨m+l, Fin.append (fun _ => c s) q, Fin.append N M, Fin.append K H,
      Fin.append X Y, ?_, ?_, ?_⟩
    · rw [sum_insert hs]
      exact seed_join (hc s) (sum_nonneg (fun _ _ => hc _)) ts t'
    · intro w
      induction w using Fin.addCases with
      | left w => simpa only [Fin.append_left] using hn w
      | right w => simpa only [Fin.append_right] using hn' w
    · intro i
      rw [sum_insert hs, ht, ht', Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]

end ThresholdHC.SharpConstants
end

/-!
# Completed averages with fresh finite seeds

Draw the first b independent seeds up front, and mix the deterministic
schedulers. On each seed event the distribution of any test of the
average agrees with its weighted tree sum. The seed events partition the
iid stream, so mixing recovers the actual independent-call experiment.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset Function
open ThresholdHC.Tier6 (Gap signMean)

local notation "Tape" => ℕ → Bool
local notation "Bank" => ℕ → (ℕ → Bool)

private theorem average_eq_on_first {A : Type*} (C : A → ℕ) (Z : A → ℝ) (hc : ∀ a, 1 ≤ C a)
    {b : ℕ} {u v : ℕ → A} (h : ∀ i < b, u i = v i) :
    let K := completedCount (fun x => (C x : ℝ)) b
    (∑ i ∈ range (K u), Z (u i)) / (K u : ℝ) = (∑ i ∈ range (K v), Z (v i)) / (K v : ℝ) := by
  intro K
  have hm (x y : ℕ → A) (he : ∀ i < b, x i = y i) : K x ≤ K y := by
    apply le_completedCount (C := fun z => (C z : ℝ)) (fun z => by exact_mod_cast hc z)
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (completedCount_fits _ b x)
    intro i hi
    rw [he i ((mem_range.mp hi).trans_le (completedCount_le _ b x))]
  rw [le_antisymm (hm u v h) (hm v u (fun i hi => (h i hi).symm))]
  congr 1
  exact sum_congr rfl fun i hi => congrArg Z (h i ((mem_range.mp hi).trans_le (completedCount_le _ b v)))

section Seed

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ]
    (C : S × (Tape) → ℕ) (Z : S × (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ s x y, (∀ j < C (s,x), x j = y j) → C (s,y) = C (s,x) ∧ Z (s,y) = Z (s,x))

include hc hp

private theorem fixed_seed_branch {b : ℕ} (s : Fin b → S) :
    let count := completedCount (fun x => (C x : ℝ)) b
    let avg := fun ω => (∑ i ∈ range (count ω), Z (ω i)) / (count ω : ℝ)
    let E := {ω : ℕ → S × (Tape) | ∀ i : Fin b, (ω i).1 = s i}
    ∃ (m : ℕ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree 1 N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (P : Measure (Tape)) [IsProbabilityMeasure P] (p : ℕ → ℕ → ℝ),
        (∀ (k : ℕ) (u : Tape), P.real {x | ∀ j < k, x j = u j} =
          p k (∑ j ∈ range k, if u j then 1 else 0)) →
        ∀ g : ℝ → ℝ,
          let ν := Measure.infinitePi (fun _ : ℕ => σ.prod P)
          IntegrableOn (fun ω => g (avg ω)) E ν ∧
          (∫ ω in E, g (avg ω) ∂ν) =
            ∑ w, ((∏ i, σ.real {s i}) * ∏ i, p (N w i) (K w i)) * g (X w) := by
  intro count avg E
  obtain ⟨defaultSeed⟩ := nonempty_of_isProbabilityMeasure σ
  let r := fun i : ℕ => if h : i < b then s ⟨i, h⟩ else defaultSeed
  let U := fun i (x : Tape) => (r i, x)
  let v : Bank := fun _ _ => false
  have h : orderedReads (fun i x => C (U i x)) (0 : Fin b → ℕ) v := by
    intro ω _ i
    simp
  obtain ⟨m, N, K, X, t, hn, ht⟩ := read_build U C Z hc (fun i => hp (r i)) b _ _ h (by simp)
  have he : readHeads (0 : Fin b → ℕ) v = 0 := by ext; simp [readHeads]
  rw [he] at t
  refine ⟨m, N, K, X, t, hn, ?_⟩
  intro P _ p hw g ν
  let T := fun (ω : ℕ → S × (Tape)) (i : ℕ) => (ω i).2
  have hT : Measurable T := by unfold T; fun_prop
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val).fst (measurableSet_singleton _)
  let G := fun u : Bank => g (avg (fun i => U i (u i)))
  have hh : (fun ω => g (avg ω)) =ᵐ[ν.restrict E] G ∘ T := by
    refine ae_restrict_of_forall_mem hE (fun ω hω => ?_)
    apply congrArg g
    apply average_eq_on_first C Z hc
    intro i hi
    exact Prod.ext (by simpa only [U, r, dite_eq_left hi] using hω ⟨i,hi⟩) rfl
  have hmass (a : Fin b → ℕ) (w : Bank) :
      ((ν.restrict E).map T).real (readCell a w) =
        (∏ i, σ.real {s i}) * ∏ i, p (a i) (readHeads a w i) := by
    refine (seed_restrict_mass σ P s a w).trans ?_
    rw [readCell_mass P p hw]
  have hu : readCell (0 : Fin b → ℕ) v = Set.univ := by ext; simp [readCell]
  have hi := ht _ _ p hmass g
  rw [hu, setIntegral_univ, integrableOn_univ] at hi
  have hG : Integrable G ((ν.restrict E).map T) := hi.1
  refine ⟨(hG.comp_measurable hT).congr hh.symm, ?_⟩
  rw [integral_congr_ae hh]
  exact (integral_map hT.aemeasurable hG.aestronglyMeasurable).symm.trans hi.2

/-- One finite randomized tree works for all gap laws and all sign kernels and all
real-valued transforms of the completed score. Its seed weights contain
the independent preselected seed vector, and it reads b flips on every
leaf. -/
theorem completed_seed_sampling_tree_all (b : ℕ) :
    let count := completedCount (fun x => (C x : ℝ)) b
    let avg := fun ω => (∑ i ∈ range (count ω), Z (ω i)) / (count ω : ℝ)
    ∃ (m : ℕ) (q : Fin m → ℝ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree q N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (μ : Measure Gap) [IsProbabilityMeasure μ] (f : Gap → ℝ) (hf : Measurable f), (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
        let _ := binaryTapeLaw_probability μ hf
        ∀ g : ℝ → ℝ, (∫ ω, g (avg ω)
          ∂Measure.infinitePi (fun _ : ℕ => σ.prod (binaryTapeLaw μ f))) =
            ∑ w, (q w * ∏ i, wordLaw μ f (N w i) (K w i)) * g (X w) := by
  intro count avg
  let I := ({μ : Measure Gap // IsProbabilityMeasure μ} ×
    {f : Gap → ℝ // Measurable f ∧ ∀ d, f d ∈ Set.Icc (0:ℝ) 1}) × (ℝ → ℝ)
  let p := fun i : I => wordLaw i.1.1.val i.1.2.val
  let P := fun i : I => binaryTapeLaw i.1.1.val i.1.2.val
  have hi (i : I) : IsProbabilityMeasure (P i) := by
    let _ := i.1.1.property
    exact binaryTapeLaw_probability i.1.1.val i.1.2.property.1
  let ν := fun i : I => Measure.infinitePi (fun _ : ℕ => σ.prod (P i))
  let E := fun s : Fin b → S => {ω : ℕ → S × (Tape) | ∀ j : Fin b, (ω j).1 = s j}
  let c := fun s : Fin b → S => ∏ i, σ.real {s i}
  let F := fun (s : Fin b → S) (i : I) => ∫ ω in E s, i.2 (avg ω) ∂ν i
  have hm (s) : MeasurableSet (E s) := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val).fst (measurableSet_singleton _)
  have hd : Pairwise (Disjoint on E) := by
    intro s t hst
    exact Set.disjoint_left.mpr fun ω hs ht => hst (funext fun j => (hs j).symm.trans (ht j))
  have he : (⋃ s, E s) = Set.univ := by
    exact Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr ⟨fun j => (ω j).1, fun _ => rfl⟩
  have hne : Nonempty S := nonempty_of_isProbabilityMeasure σ
  have hmixed := weighted_tree_mix (b := b) p (fun i => i.2) F c
    (fun s => prod_nonneg fun _ _ => measureReal_nonneg)
  have hbranch := fixed_seed_branch σ C Z hc hp (b := b)
  have htest (i : I) :=
    @binaryTapeLaw_word i.1.1.val i.1.1.property i.1.2.val i.1.2.property.1 i.1.2.property.2
  obtain ⟨m, q, N, K, X, t, hn, ht⟩ := hmixed (fun s => by
    obtain ⟨m, N, K, X, t, hn, ht⟩ := hbranch s
    exact ⟨m, N, K, X, t, hn, fun i => (ht _ _ (htest i) i.2).2⟩)
    univ univ_nonempty
  have hc1 : (∑ s, c s) = 1 := seed_prob_sum σ b
  rw [hc1] at t
  refine ⟨m, q, N, K, X, t, hn, ?_⟩
  intro μ hμ f hf hv _ g
  let i : I := ((⟨μ,hμ⟩,⟨f, hf, hv⟩), g)
  have hint (s) : IntegrableOn (fun ω => g (avg ω)) (E s) (ν i) := by
    obtain ⟨_, _, _, _, _, _, h⟩ := hbranch s
    exact (h _ _ (htest i) g).1
  have hsum := integral_iUnion_fintype hm hd hint
  rw [he, setIntegral_univ] at hsum
  exact hsum.trans (ht i)

/-- One finite randomized tree works for all sign kernels and all
real-valued transforms of the completed score. Its seed weights contain
the independent preselected seed vector, and it reads b flips on every
leaf. -/
theorem completed_seed_sampling_tree (μ : Measure Gap) [IsProbabilityMeasure μ] (b : ℕ) :
    let count := completedCount (fun x => (C x : ℝ)) b
    let avg := fun ω => (∑ i ∈ range (count ω), Z (ω i)) / (count ω : ℝ)
    ∃ (m : ℕ) (q : Fin m → ℝ) (N K : Fin m → Fin b → ℕ) (X : Fin m → ℝ),
      SamplingTree q N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (f : Gap → ℝ) (hf : Measurable f), (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
        let _ := binaryTapeLaw_probability μ hf
        ∀ g : ℝ → ℝ, (∫ ω, g (avg ω)
          ∂Measure.infinitePi (fun _ : ℕ => σ.prod (binaryTapeLaw μ f))) =
            ∑ w, (q w * ∏ i, wordLaw μ f (N w i) (K w i)) * g (X w) := by
  obtain ⟨m,q,N,K,X,t,hn,h⟩ := completed_seed_sampling_tree_all σ C Z hc hp b
  exact ⟨m,q,N,K,X,t,hn,h μ⟩

end Seed

variable (μ : Measure Gap) [IsProbabilityMeasure μ] {S : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ] {B : ℝ}

/-- A single completed-average tree, independent of the unknown sign
law, realizes any uniform bound computed in the iid tape model. The
post-processing g can be any real function, in particular shift and clip. -/
theorem completed_seed_hard_tree_risk (C : S × (Tape) → ℕ) (Z : S × (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ s x y, (∀ j < C (s,x), x j = y j) → C (s,y) = C (s,x) ∧ Z (s,y) = Z (s,x))
    {b : ℕ} (hb : (b : ℝ) ≤ B) (g : ℝ → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f : Gap → ℝ, ∀ hf : Measurable f, (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      let _ := binaryTapeLaw_probability μ hf
      let K := completedCount (fun x => (C x : ℝ)) b
      let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
      (∫ ω, (g (avg ω) - signMean μ f)^2
        ∂Measure.infinitePi (fun _ : ℕ => σ.prod (binaryTapeLaw μ f))) ≤ R) :
    R ∈ hardTreeRiskSet μ B := by
  obtain ⟨m, q, N, K, X, t, hn, ht⟩ := completed_seed_sampling_tree σ C Z hc hp μ b
  refine ⟨hr, m, b, q, g ∘ X, N, K, fun _ => b, t, ?_, ?_⟩
  · intro w
    rw [← Nat.cast_sum, hn]
    exact hb
  · intro f hf hv P
    let _ := binaryTapeLaw_probability μ hf
    have hh := ht f hf hv (fun x => (g x - signMean μ f)^2)
    simp only [P, Function.comp_apply]
    exact hh.symm.trans_le (h f hf hv)

/-- Direct one-call moment criterion for an upper bound on the actual
hard-tree minimax risk. It contains no assumption on a budgeted procedure. -/
theorem hardTreeMinimax_of_seed_call (C : S × (Tape) → ℕ) (Z : S × (Tape) → ℝ)
    (hc : ∀ x, 1 ≤ C x)
    (hp : ∀ s x y, (∀ j < C (s,x), x j = y j) → C (s,y) = C (s,x) ∧ Z (s,y) = Z (s,x))
    (hm : Measurable C) (hZ : Measurable Z)
    {b : ℕ} (hb : (b : ℝ) ≤ B) (hb' : 0 < b)
    {N η : ℝ} (hN : ∀ x, (C x : ℝ) ≤ N) (hn : 4 * N ≤ b) (hη : η < 1 / 4)
    {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      let P := σ.prod (binaryTapeLaw μ f)
      let m := ∫ x, Z x ∂P
      let v := ProbabilityTheory.variance Z P
      let c := ∫ x, (C x : ℝ) ∂P
      let p := P.real {x | η * b < C x}
      MemLp Z 2 P ∧ v * c / (1 - 2 * η) +
        2 * c * (∫ x, (if η * b < C x then (Z x - m)^2 else 0) ∂P) +
        2 * p * v * (b + N) + b * (m + 1/2 - signMean μ f)^2 ≤ b * R) :
    (hardTreeMinimax μ B)^2 ≤ R := by
  apply hardTreeMinimax_sq_le
  refine completed_seed_hard_tree_risk μ σ C Z hc hp hb (fun z => max 0 (min 1 (z + 1/2))) hr ?_
  intro f hf hv
  let _ := binaryTapeLaw_probability μ hf
  have hcall := h f hf hv
  have he := completed_clipped_mse (C := fun x => (C x : ℝ)) (fun x => by exact_mod_cast hc x)
    hN hn hη (by fun_prop) hZ hcall.1 (signMean_mem μ hf hv)
  exact le_of_mul_le_mul_left (he.trans hcall.2) (by positivity)

end ThresholdHC.SharpConstants
end
