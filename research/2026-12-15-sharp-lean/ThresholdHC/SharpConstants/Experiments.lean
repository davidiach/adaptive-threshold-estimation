import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.Information

/-!
# Cutting a finite adaptive tree at an arbitrary number of reads

A cut produces a new finite tree and a map of old leaves to new ones.
The map preserves the completed histories and pushes forward the full law
for every consistent word distribution. To keep the same index type, we
retain unused indices as zero-mass leaves.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset

variable {W L : Type*} [DecidableEq W] [DecidableEq L]
variable {q q' : W → ℝ} {N K N' K' : W → L → ℕ} {b n k : L → ℕ} {c : ℝ} {s : Finset W}

private theorem replace_leaves (tree : SamplingTree q N K b c n k s)
    (he : ∀ w ∈ s, q' w = q w ∧ N' w = N w ∧ K' w = K w) :
    SamplingTree q' N' K' b c n k s := by
  induction tree with
  | stop b w =>
    obtain ⟨eq₁,eq₂,eq₃⟩ := he w (mem_singleton_self w)
    rw [← eq₁,← eq₂,← eq₃]
    exact .stop b w
  | flip i hd _ _ ih₀ ih₁ =>
    exact .flip i hd (ih₀ fun w hw => he w (mem_union_left _ hw))
      (ih₁ fun w hw => he w (mem_union_right _ hw))
  | randomize h₀ h₁ hd _ _ ih₀ ih₁ =>
    exact .randomize h₀ h₁ hd (ih₀ fun w hw => he w (mem_union_left _ hw))
      (ih₁ fun w hw => he w (mem_union_right _ hw))

private theorem zero_reads (w : W) (hw : w ∈ s) (hc : 0 ≤ c) :
    SamplingTree (fun x => if x = w then c else 0) (fun _ => n) (fun _ => k) b c n k s := by
  let Q : W → ℝ := fun x => if x = w then c else 0
  have one (v : W) : SamplingTree Q (fun _ => n) (fun _ => k) b (Q v) n k {v} := .stop b v
  have build (r : Finset W) (hr : w ∉ r) :
      SamplingTree Q (fun _ => n) (fun _ => k) b c n k (insert w r) := by
    induction r using Finset.induction_on with
    | empty => simpa [Q] using one w
    | insert v r hv ih =>
      have hwv : w ≠ v := (not_or.mp (mt mem_insert.mpr hr)).1
      have hw' : w ∉ r := (not_or.mp (mt mem_insert.mpr hr)).2
      have hd : Disjoint {v} (insert w r) := by simp [hv,hwv.symm]
      have hv₀ : 0 ≤ Q v := by simp [Q,hwv.symm]
      have h := SamplingTree.randomize hv₀ hc hd (one v) (ih hw')
      simpa only [show Q v = 0 by simp [Q,hwv.symm],zero_add,singleton_union,
        insert_comm v w] using h
  simpa only [insert_erase hw] using build (s.erase w) (notMem_erase w s)

variable [Fintype L]

private theorem subtree_mass (tree : SamplingTree q N K b c n k s) (hk : k ≤ n)
    (p : ℕ → ℕ → ℝ) (hp : ∀ a j, j ≤ a → p (a+1) j + p (a+1) (j+1) = p a j) :
    (∑ w ∈ s, q w * ∏ i, p (N w i) (K w i)) = c * ∏ i, p (n i) (k i) := by
  induction tree with
  | stop => rw [sum_singleton]
  | randomize _ _ hd _ _ ih₀ ih₁ =>
    rw [sum_union hd,ih₀ hk,ih₁ hk,add_mul]
  | @flip b n k c left right i hd _ _ ih₀ ih₁ =>
    have h₀ : k ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using Nat.le.step (hk i)
      · simpa [hj] using hk j
    have h₁ : update k i (k i+1) ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hk i
      · simpa [hj] using hk j
    have factor (a : ℕ) :
        (∏ j, p (update n i (n i+1) j) (update k i a j)) =
        p (n i+1) a * ∏ j ∈ univ.erase i, p (n j) (k j) := by
      rw [← mul_prod_erase univ _ (mem_univ i),update_self,update_self]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1]
    have ft := factor (k i)
    rw [update_eq_self] at ft
    rw [sum_union hd,ih₀ h₀,ih₁ h₁,ft,factor,← mul_add,← add_mul,hp _ _ (hk i),
      mul_prod_erase univ (fun j => p (n j) (k j)) (mem_univ i)]

/-- Certificate for a cut at total read count `D`. The output at a completed
leaf can be reused because that leaf is fixed by the map `F`. -/
def HasTreeCut (q : W → ℝ) (N K : W → L → ℕ) (b : L → ℕ) (c : ℝ)
    (n k : L → ℕ) (s : Finset W) (D : ℕ) : Prop :=
  ∃ (q' : W → ℝ) (N' K' : W → L → ℕ) (F : W → W),
    SamplingTree q' N' K' b c n k s ∧
    (∀ v ∈ s, F v ∈ s ∧ (∑ i, N' (F v) i) = min (∑ i, N v i) D ∧
      ((∑ i, N' (F v) i) < D → F v = v)) ∧
    ∀ p : ℕ → ℕ → ℝ, (∀ a j, j ≤ a → p (a+1) j + p (a+1) (j+1) = p a j) →
      ∀ w ∈ s, (∑ v ∈ s, if F v = w then q v*∏ i, p (N v i) (K v i) else 0) =
        q' w*∏ i, p (N' w i) (K' w i)

private theorem side_mass {s₀ s₁ : Finset W} (hd : Disjoint s₀ s₁)
    {F₀ F : W → W} {w : W} (hw : w ∈ s₀)
    (h₀ : ∀ v ∈ s₀, F v = F₀ v) (h₁ : ∀ v ∈ s₁, F v ∈ s₁) (a : W → ℝ) :
    (∑ v ∈ s₀ ∪ s₁, if F v = w then a v else 0) =
    ∑ v ∈ s₀, if F₀ v = w then a v else 0 := by
  rw [sum_union hd]
  have hzero : (∑ v ∈ s₁, if F v = w then a v else 0) = 0 := by
    refine sum_eq_zero fun v hv => ite_eq_right ?_
    intro e
    exact disjoint_left.mp hd hw (e ▸ h₁ v hv)
  rw [hzero,add_zero]
  exact sum_congr rfl fun v hv => by rw [h₀ v hv]

private theorem combine_cut {b₀ b₁ n₀ n₁ k₀ k₁ : L → ℕ} {c₀ c₁ : ℝ}
    {s₀ s₁ : Finset W} {D : ℕ} (hd : Disjoint s₀ s₁)
    (h₀ : HasTreeCut q N K b₀ c₀ n₀ k₀ s₀ D) (h₁ : HasTreeCut q N K b₁ c₁ n₁ k₁ s₁ D)
    (join : ∀ q' N' K',
      SamplingTree q' N' K' b₀ c₀ n₀ k₀ s₀ → SamplingTree q' N' K' b₁ c₁ n₁ k₁ s₁ →
      SamplingTree q' N' K' b c n k (s₀ ∪ s₁)) :
    HasTreeCut q N K b c n k (s₀ ∪ s₁) D := by
  obtain ⟨q₀,N₀,K₀,F₀,t₀,hf₀,hm₀⟩ := h₀
  obtain ⟨q₁,N₁,K₁,F₁,t₁,hf₁,hm₁⟩ := h₁
  let F := fun v => if v ∈ s₀ then F₀ v else F₁ v
  let Q := fun v => if v ∈ s₀ then q₀ v else q₁ v
  let U := fun v => if v ∈ s₀ then N₀ v else N₁ v
  let V := fun v => if v ∈ s₀ then K₀ v else K₁ v
  have hnot (v) (hv : v ∈ s₁) : v ∉ s₀ := disjoint_right.mp hd hv
  have e₀ (v) (hv : v ∈ s₀) : F v = F₀ v := ite_eq_left hv
  have e₁ (v) (hv : v ∈ s₁) : F v = F₁ v := ite_eq_right (hnot v hv)
  have f₀ (v) (hv : v ∈ s₀) : F v ∈ s₀ := (e₀ v hv).symm ▸ (hf₀ v hv).1
  have f₁ (v) (hv : v ∈ s₁) : F v ∈ s₁ := (e₁ v hv).symm ▸ (hf₁ v hv).1
  refine ⟨Q,U,V,F,join _ _ _
    (replace_leaves t₀ (fun v hv => by simp [Q,U,V,hv]))
    (replace_leaves t₁ (fun v hv => by simp [Q,U,V,hnot v hv])),?_,?_⟩
  · intro v hv
    rcases mem_union.mp hv with h|h
    · refine ⟨mem_union_left _ (f₀ v h),?_⟩
      simpa only [U,e₀ v h,(hf₀ v h).1,↓reduceIte] using (hf₀ v h).2
    · refine ⟨mem_union_right _ (f₁ v h),?_⟩
      simpa only [U,e₁ v h,hnot _ (hf₁ v h).1,↓reduceIte] using (hf₁ v h).2
  · intro p hp w hw
    rcases mem_union.mp hw with h|h
    · rw [side_mass hd h e₀ f₁,hm₀ p hp w h]
      simp only [Q,U,V,h,↓reduceIte]
    · rw [union_comm,side_mass hd.symm h e₁ f₀,hm₁ p hp w h]
      simp only [Q,U,V,hnot w h,↓reduceIte]

omit [Fintype L] in
private theorem reads_ge (tree : SamplingTree q N K b c n k s) : ∀ v ∈ s, n ≤ N v := by
  induction tree with
  | stop => simp
  | randomize _ _ _ _ _ ih₀ ih₁ =>
    intro v hv
    exact (mem_union.mp hv).elim (ih₀ v) (ih₁ v)
  | @flip b n k c left right i _ _ _ ih₀ ih₁ =>
    intro v hv
    have h : n ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i <;> simp [hj]
    exact h.trans ((mem_union.mp hv).elim (ih₀ v) (ih₁ v))

private theorem start_cut (tree : SamplingTree q N K b c n k s) (hc : 0 ≤ c) (hk : k ≤ n) :
    HasTreeCut q N K b c n k s (∑ i, n i) := by
  have hs : s.Nonempty := by
    clear hk hc
    induction tree with
    | stop => simp
    | flip _ _ _ _ ih _ => exact ih.mono (subset_union_left)
    | randomize _ _ _ _ _ ih _ => exact ih.mono (subset_union_left)
  obtain ⟨w, hw⟩ := hs
  refine ⟨_,_,_,fun _ => w,zero_reads w hw hc,?_,?_⟩
  · intro v hv
    have h : (∑ i, n i) ≤ ∑ i, N v i := sum_le_sum (fun i _ => reads_ge tree v hv i)
    simp [hw,min_eq_right h]
  · intro p hp v _
    by_cases h : v = w
    · subst v
      simpa only [↓reduceIte] using subtree_mass tree hk p hp
    · simp [h,Ne.symm h]

/-- Every finite tree admits a cut after any additional number of reads. -/
theorem SamplingTree.cut (tree : SamplingTree q N K b c n k s) (hc : 0 ≤ c)
    (hk : k ≤ n) (M : ℕ) :
    HasTreeCut q N K b c n k s ((∑ i, n i) + M) := by
  induction tree generalizing M with
  | stop b w =>
    refine ⟨q,N,K,id,.stop b w,?_,?_⟩
    · simp
    · simp
  | randomize h₀ h₁ hd _ _ ih₀ ih₁ =>
    exact combine_cut hd (ih₀ h₀ hk M) (ih₁ h₁ hk M)
      (fun _ _ _ => SamplingTree.randomize h₀ h₁ hd)
  | @flip b n k c left right i hd tl hd' ih₀ ih₁ =>
    cases M with
    | zero => exact start_cut (.flip i hd tl hd') hc hk
    | succ M =>
      have h₀ : k ≤ update n i (n i+1) := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using Nat.le.step (hk i)
        · simpa [hj] using hk j
      have h₁ : update k i (k i+1) ≤ update n i (n i+1) := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using hk i
        · simpa [hj] using hk j
      have he : (∑ j, update n i (n i+1) j) + M = (∑ j, n j) + (M+1) := by
        rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
        have h := add_sum_erase univ n (mem_univ i)
        omega
      rw [← he]
      exact combine_cut hd (ih₀ hc h₀ M) (ih₁ hc h₁ M) (fun _ _ _ => SamplingTree.flip i hd)

end ThresholdHC.SharpConstants
end

/-!
# Unbounded stopping times from their finite observed prefixes

We keep the underlying sample space arbitrary. At each finite depth the
observed prefix is a finite adaptive tree. On a completed leaf, the terminal
output has a conditional law that does not depend on the unknown sign
kernel. It may have continuous support and need not be bounded.

The approximating tree returns the conditional mean at completed leaves,
and 1/2 if the depth limit is reached. A tangent-line form of Jensen's
inequality handles the first case. On the other leaves we charge at most
1/4 to at least M reads. This gives the explicit B/(4M) error bound.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset Filter
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A finite observed prefix of each depth. `T` counts all flips of the
experiment and `X` is its eventual output. A leaf includes all random choices
needed to determine the observed action and flip history. Residual seed
randomness in the output is represented by the leaf kernel `Y`. -/
def HasAdaptivePrefixes (μ : Measure Gap) (ν : (Gap → ℝ) → Measure Ω)
    (T : Ω → ℕ) (X : Ω → ℝ) : Prop :=
  ∀ M : ℕ, 0 < M →
  ∃ (m l : ℕ) (q : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ)
    (leaf : Ω → Fin m) (Y : Fin m → Measure ℝ),
    SamplingTree q N K b 1 0 0 univ ∧ Measurable leaf ∧
    ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      let C := fun w => ∑ i, (N w i:ℝ)
      (∀ᵐ ω ∂ν f, C (leaf ω) = min (T ω:ℝ) (M:ℝ)) ∧
      ∀ w, let A := {ω | leaf ω = w}
           (ν f).real A = q w*∏ j, wordLaw μ f (N w j) (K w j) ∧
           (C w < M → ((ν f).restrict A).map X = (ν f A) • Y w)

private theorem fiber_sum {m : ℕ} (leaf : Ω → Fin m) (hl : Measurable leaf)
    {ν : Measure Ω} {g : Ω → ℝ} (hg : Integrable g ν) :
    (∑ w, ∫ ω in {ω | leaf ω = w}, g ω ∂ν) = ∫ ω, g ω ∂ν := by
  have hs (w) : MeasurableSet {ω | leaf ω = w} := hl (measurableSet_singleton w)
  simp_rw [← integral_indicator (hs _)]
  rw [← integral_finsetSum _ (fun w _ => hg.indicator (hs w))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [sum_eq_single (leaf ω)]
  · simp [Set.indicator]
  · intro w _ hw; simp [Set.indicator,Ne.symm hw]
  · simp

private theorem integral_of_lintegral_bound {ν : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ ω, ENNReal.ofReal (g ω) ∂ν) ≤ ENNReal.ofReal B) :
    Integrable g ν ∧ (∫ ω, g ω ∂ν) ≤ B := by
  have h₀ : 0 ≤ᵐ[ν] g := ae_of_all _ hn
  have hi : Integrable g ν := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀,ENNReal.ofReal_le_ofReal_iff hB] at h
  exact ⟨hi,h⟩

private theorem mean_loss {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → ℝ}
    (hm : Measurable X) {θ : ℝ}
    (hx : Integrable (fun ω => (X ω-θ)^2) ν)
    (A : Set Ω) (Y : Measure ℝ) (he : (ν.restrict A).map X = (ν A) • Y) :
    ν.real A * ((∫ y, y ∂Y)-θ)^2 ≤ ∫ ω in A, (X ω-θ)^2 ∂ν := by
  let z := ∫ y, y ∂Y
  have hz : (∫ ω in A, X ω ∂ν) = ν.real A*z := by
    rw [← integral_map (f := fun y : ℝ => y) hm.aemeasurable
      measurable_id.aestronglyMeasurable, he, integral_smul_measure]
    rfl
  have hi : Integrable X ν := by
    apply (hx.add (integrable_const (θ^2+1))).mono' hm.aestronglyMeasurable
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (X ω-θ+1/2),sq_nonneg (X ω-θ-1/2),
      sq_nonneg (θ+1/2),sq_nonneg (θ-1/2)]
  have h := integral_mono ((hi.integrableOn (s := A) |>.const_mul (2*(z-θ))).add
      (integrable_const (θ^2-z^2))) (hx.integrableOn (s := A))
    (fun ω => by dsimp; nlinarith only [sq_nonneg (X ω-z)])
  simp only [Pi.add_apply] at h
  rw [integral_add ((hi.integrableOn (s := A)).const_mul _) (integrable_const _),
    integral_const_mul,hz,setIntegral_const,smul_eq_mul] at h
  change ν.real A * (z-θ)^2 ≤ _
  linarith only [h]

/-- Quantitative conditional-mean truncation, on an arbitrary measurable
sample space. No integrability of the output beyond finite loss is assumed. -/
theorem prefix_truncation {m : ℕ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (leaf : Ω → Fin m) (hl : Measurable leaf)
    (X : Ω → ℝ) (hX : Measurable X) (T : Ω → ℕ)
    (C : Fin m → ℝ) (Y : Fin m → Measure ℝ) (M : ℝ) (hM : 0 < M)
    (hwork : ∀ᵐ ω ∂ν, C (leaf ω) = min (T ω:ℝ) M)
    (hy : ∀ w, C w < M →
      (ν.restrict {ω | leaf ω = w}).map X = ν {ω | leaf ω = w} • Y w)
    (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1)
    (B R : ℝ) (hT : Integrable (fun ω => (T ω:ℝ)) ν)
    (hx : Integrable (fun ω => (X ω-θ)^2) ν)
    (hb : (∫ ω, (T ω:ℝ) ∂ν) ≤ B) (hr : (∫ ω, (X ω-θ)^2 ∂ν) ≤ R)
    (hc : ∀ w, 0 ≤ C w) :
    let P := fun w => ν.real {ω | leaf ω = w}
    let Z := fun w => if C w < M then (∫ y, y ∂Y w) else 1/2
    (∑ w, P w*C w) ≤ B ∧ (∑ w, P w*(Z w-θ)^2) ≤ R + B/(4*M) := by
  intro P Z
  let A := fun w => {ω | leaf ω = w}
  have hw (w) : P w*C w ≤ ∫ ω in A w, (T ω:ℝ) ∂ν := by
    have hs : MeasurableSet (A w) := hl (measurableSet_singleton w)
    change ν.real (A w)*C w ≤ _
    rw [← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on_ae (integrable_const _) hT.integrableOn hs ?_
    filter_upwards [hwork] with ω hω hmem
    change leaf ω = w at hmem
    rw [← hmem,hω]
    exact min_le_left _ _
  have hcost : (∑ w, P w*C w) ≤ B :=
    (sum_le_sum (fun w _ => hw w)).trans ((fiber_sum leaf hl hT).trans_le hb)
  refine ⟨hcost,?_⟩
  have hloss (w) : P w*(Z w-θ)^2 ≤ (∫ ω in A w, (X ω-θ)^2 ∂ν) + P w*C w/(4*M) := by
    have hp : 0 ≤ P w := measureReal_nonneg
    by_cases h : C w < M
    · simp only [Z,h,↓reduceIte]
      exact (mean_loss hX hx (A w) (Y w) (hy w h)).trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg hp (hc w)) (by positivity)))
    · simp only [Z,h,↓reduceIte]
      apply le_add_of_nonneg_of_le (integral_nonneg (fun _ => sq_nonneg _))
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      have hh : (1/2-θ)^2 ≤ 1/4 := by nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)]
      exact hh.trans ((le_div_iff₀ (by positivity : 0 < 4*M)).mpr (by linarith))
  apply (sum_le_sum (s := univ) (fun w _ => hloss w)).trans
  rw [sum_add_distrib,← sum_div]
  exact add_le_add ((fiber_sum leaf hl hx).trans_le hr)
    (div_le_div_of_nonneg_right hcost (by positivity))

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem signMean_mem {f : Gap → ℝ} (hm : Measurable f) (hf : ∀ d, f d ∈ Icc (0:ℝ) 1) :
    signMean μ f ∈ Icc (0:ℝ) 1 := by
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun d => by rw [Real.norm_eq_abs,abs_of_nonneg (hf d).1]; exact (hf d).2)
  exact ⟨integral_nonneg (fun d => (hf d).1),
    (integral_mono hi (integrable_const (1:ℝ)) (fun d => (hf d).2)).trans_eq (by simp)⟩

/-- Finite approximability follows from the laws of observed prefixes,
uniform expected work and a finite uniform squared-error bound. Both input
budgets use nonnegative integrals so nonintegrable losses cannot be hidden
by the zero convention for the real Bochner integral. -/
theorem HasAdaptivePrefixes.approximable {ν : (Gap → ℝ) → Measure Ω}
    {T : Ω → ℕ} {X : Ω → ℝ} (hp : HasAdaptivePrefixes μ ν T X)
    (hT : Measurable T) (hX : Measurable X)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      IsProbabilityMeasure (ν f) ∧
      (∫⁻ ω, ENNReal.ofReal (T ω:ℝ) ∂ν f) ≤ ENNReal.ofReal B ∧
      (∫⁻ ω, ENNReal.ofReal ((X ω-signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal R) :
    ApproximableRisk μ B R := by
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (B/(4*ε))
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  have he : B/(4*M) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < 4*ε)).mp hM]
  obtain ⟨m,l,q,N,K,b,leaf,Y,tree,hl,ha⟩ := hp M (by exact_mod_cast hm)
  let C := fun w => ∑ i, (N w i:ℝ)
  let Z := fun w => if C w < M then (∫ y, y ∂Y w) else 1/2
  refine ⟨m,l,q,Z,N,K,b,tree,?_⟩
  intro f hf hv P
  obtain ⟨hν,hw,hr⟩ := h f hf hv
  obtain ⟨ht,hy⟩ := ha f hf hv
  obtain ⟨hwi,hwb⟩ := integral_of_lintegral_bound (by fun_prop)
    (fun ω => Nat.cast_nonneg (T ω)) hB hw
  obtain ⟨hri,hrb⟩ := integral_of_lintegral_bound (by fun_prop)
    (fun ω => sq_nonneg (X ω-signMean μ f)) hR hr
  have hh := prefix_truncation (ν := ν f) leaf hl X hX T C Y M hm ht
    (fun w => (hy w).2) (signMean μ f) (signMean_mem μ hf hv)
    B R hwi hri hwb hrb (by intro w; unfold C; positivity)
  have heq (w) : P w = (ν f).real {ω | leaf ω = w} := (hy w).1.symm
  simp_rw [heq]
  exact ⟨hh.1, hh.2.trans (add_le_add le_rfl he)⟩

end ThresholdHC.SharpConstants
end

/-!
# Minimax RMS over finite randomized adaptive trees

For each fixed budget the supremum of the expected flip count is
constrained. The number of leaves, the number of labels, and all the
per-label depth allowances are unrestricted finite numbers. In particular
there is no common bound on the depths of competing strategies.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap)

/-- Uniform squared-error bounds realized by individual sampling trees
at expected cost at most B. -/
def finiteTreeRiskSet (B : ℝ) : Set ℝ :=
  {R | 0 ≤ R ∧
    ∃ (m l : ℕ) (q X : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ),
      SamplingTree q N K b 1 0 0 univ ∧
      ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
        let P := fun w => q w * ∏ j, wordLaw μ f (N w j) (K w j)
        (∑ w, P w * (∑ i, (N w i : ℝ))) ≤ B ∧
        (∑ w, P w * (X w - signMean μ f)^2) ≤ R}

/-- The minimax RMS for the class of all finite randomized trees. -/
def finiteTreeMinimax (B : ℝ) : ℝ := √(sInf (finiteTreeRiskSet μ B))

theorem finiteTreeRiskSet_bddBelow (B : ℝ) : BddBelow (finiteTreeRiskSet μ B) :=
  ⟨0, fun _ h => h.1⟩

variable [IsProbabilityMeasure μ] {B : ℝ}

/-- The no-flip estimate 1/2 is feasible and has MSE at most 1/4. -/
theorem finiteTreeRiskSet_quarter (hB : 0 ≤ B) : 1 / 4 ∈ finiteTreeRiskSet μ B := by
  refine ⟨by norm_num, 1, 0, fun _ => 1, fun _ => 1/2, 0, 0, 0, ?_, ?_⟩
  · have h : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp
    rw [h]
    exact SamplingTree.stop _ _
  · intro f hf hv P
    have hi : Integrable f μ :=
      Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hv)
    have h0 : 0 ≤ signMean μ f := integral_nonneg (fun d => (hv d).1)
    have h1 : signMean μ f ≤ 1 :=
      (integral_mono hi (integrable_const (1:ℝ)) (fun d => (hv d).2)).trans_eq (by simp)
    simp only [P, Fintype.prod_empty, Fintype.sum_empty, one_mul, mul_zero,
      Fin.sum_univ_one]
    exact ⟨hB, by nlinarith⟩

theorem finiteTreeMinimax_sq (hB : 0 ≤ B) :
    (finiteTreeMinimax μ B)^2 = sInf (finiteTreeRiskSet μ B) :=
  Real.sq_sqrt (le_csInf ⟨_, finiteTreeRiskSet_quarter μ hB⟩ (fun _ h => h.1))

theorem finiteTreeMinimax_approximable (hB : 1 ≤ B) :
    0 ≤ finiteTreeMinimax μ B ∧ ApproximableRisk μ B ((finiteTreeMinimax μ B)^2) := by
  have hb := zero_le_one.trans hB
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  rw [finiteTreeMinimax_sq μ hb]
  intro ε hε
  obtain ⟨r, ⟨_, m, l, q, X, N, K, b, tree, h⟩, hr⟩ :=
    exists_lt_of_csInf_lt (s := finiteTreeRiskSet μ B) ⟨_, finiteTreeRiskSet_quarter μ hb⟩
      (lt_add_of_pos_right _ hε)
  exact ⟨m, l, q, X, N, K, b, tree,
    fun f hf hv => ⟨(h f hf hv).1, (h f hf hv).2.trans hr.le⟩⟩

/-- Finite approximability cannot improve the finite-tree infimum.
Together with the previous theorem this identifies the minimum in the
closure, without assuming that a finite optimizing tree exists. -/
theorem finiteTreeMinimax_sq_le {R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (h : ApproximableRisk μ B R) : (finiteTreeMinimax μ B)^2 ≤ R := by
  rw [finiteTreeMinimax_sq μ hB]
  by_contra! hbad
  obtain ⟨r, hr, hr'⟩ := exists_between hbad
  obtain ⟨m, l, q, X, N, K, b, tree, h'⟩ := h (r - R) (sub_pos.mpr hr)
  have he : R + (r - R) ∈ finiteTreeRiskSet μ B :=
    ⟨by linarith, m, l, q, X, N, K, b, tree, h'⟩
  linarith only [hr', csInf_le (finiteTreeRiskSet_bddBelow μ B) he]

/-- Pricing all directions gives the finite-tree minimax lower bound
without a separate risk approximation hypothesis. -/
theorem oneCoinDual_le_liminf_finiteTreeMinimax :
    oneCoinDual μ ≤ liminf (fun B => ENNReal.ofReal (B * (finiteTreeMinimax μ B)^2)) atTop := by
  apply oneCoinDual_le_liminf
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  exact (finiteTreeMinimax_approximable μ hB).2

end ThresholdHC.SharpConstants
end

/-!
# Minimax lower bounds in the observed-prefix model

The class of experiments is specified by the laws of their finite observed
prefixes. The probability space, randomized choices, and terminal outputs
are arbitrary. We use the square root of the infimum of uniform MSE bounds.
This model is separate from Tier6's construction by infinite products.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean modulus)

/-- Achievable finite upper bounds on uniform mean squared error for the
observed-prefix model. Both work and loss are measured by nonnegative
integrals on the full experiment. -/
def prefixRiskSet (μ : Measure Gap) (B : ℝ) : Set ℝ :=
  {R | 0 ≤ R ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : (Gap → ℝ) → Measure Ω)
      (T : Ω → ℕ) (X : Ω → ℝ),
    HasAdaptivePrefixes μ ν T X ∧ Measurable T ∧ Measurable X ∧
    ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      IsProbabilityMeasure (ν f) ∧
      (∫⁻ ω, ENNReal.ofReal (T ω:ℝ) ∂ν f) ≤ ENNReal.ofReal B ∧
      (∫⁻ ω, ENNReal.ofReal ((X ω-signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal R}

/-- Minimax RMS risk for the expected-budget observed-prefix experiment. -/
def prefixMinimax (μ : Measure Gap) (B : ℝ) : ℝ := √(sInf (prefixRiskSet μ B))

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Stopping before the first flip and returning 1/2 is always feasible. -/
theorem prefixRiskSet_quarter (B : ℝ) : 1/4 ∈ prefixRiskSet μ B := by
  let ν := fun _ : Gap → ℝ => Measure.dirac ()
  let T := fun _ : Unit => (0:ℕ)
  let X := fun _ : Unit => (1/2:ℝ)
  refine ⟨by norm_num, Unit, inferInstance, ν, T, X, ?_,
    measurable_const, measurable_const, ?_⟩
  · intro M hM
    let q := fun _ : Fin 1 => (1:ℝ)
    let N := fun _ : Fin 1 => (0 : Fin 0 → ℕ)
    let leaf := fun _ : Unit => (0:Fin 1)
    let Y := fun _ : Fin 1 => Measure.dirac (1/2:ℝ)
    refine ⟨1,0,q,N,N,0,leaf,Y,?_,measurable_const,?_⟩
    · have h : (univ : Finset (Fin 1)) = {0} := by ext w; simp
      rw [h]
      exact SamplingTree.stop 0 0
    · intro f _ _ C
      refine ⟨ae_of_all _ (fun ω => by simp [C,T]),?_⟩
      intro w A
      have ha : A = Set.univ := by ext ω; simp [A,leaf]; exact Subsingleton.elim _ _
      rw [ha]
      simp [ν,q,Y,X,Measure.map_dirac' measurable_const]
  · intro f hf hv
    have hh := signMean_mem μ hf hv
    have he : (1/2-signMean μ f)^2 ≤ 1/4 :=
      by nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    refine ⟨inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())), ?_, ?_⟩
    · simp [ν,T]
    · rw [show ν f = Measure.dirac () from rfl, lintegral_dirac]
      exact ENNReal.ofReal_le_ofReal he

/-- The expected-budget minimax risk itself can be approached by finite
randomized trees at the same budget, even if the infimum is not attained. -/
theorem prefixMinimax_approximable {B : ℝ} (hB : 0 ≤ B) :
    ApproximableRisk μ B ((prefixMinimax μ B)^2) := by
  have hn : (prefixRiskSet μ B).Nonempty := ⟨_,prefixRiskSet_quarter μ B⟩
  have hi : 0 ≤ sInf (prefixRiskSet μ B) := le_csInf hn (fun _ h => h.1)
  unfold prefixMinimax
  rw [Real.sq_sqrt hi]
  intro ε hε
  obtain ⟨R,hR,he⟩ := exists_lt_of_csInf_lt hn
    (show sInf (prefixRiskSet μ B) < sInf (prefixRiskSet μ B) + ε/2 from
      lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨hr,Ω,mΩ,ν,T,X,hp,hT,hX,hw⟩ := hR
  obtain ⟨m,l,q,Z,N,K,b,tree,ha⟩ := hp.approximable μ hT hX hB hr hw
    (ε/2) (half_pos hε)
  refine ⟨m,l,q,Z,N,K,b,tree,?_⟩
  intro f hf hv P
  exact ⟨(ha f hf hv).1, (ha f hf hv).2.trans (by linarith only [he])⟩

/-- Nonasymptotic transcript bound in the full observed-prefix model. -/
theorem prefixMinimax_lower {B u H : ℝ} {h : Gap → ℝ} (hB : 0 ≤ B)
    (hm : Measurable h) (hb : ∀ d, |h d| ≤ H) (hu : 0 < u) (huH : u*H < 1) :
    ((∫ d, h d ∂μ)^2/4)/(B*oneCoinJ μ h/(1-u*H)^2 + π^2/u^2) ≤
      (prefixMinimax μ B)^2 :=
  (prefixMinimax_approximable μ hB).lower_bound μ hB hm hb hu huH

/-- The dual lower bound requires no inverse-moment hypothesis. -/
theorem prefixMinimax_oneCoinDual :
    oneCoinDual μ ≤ liminf (fun B => ENNReal.ofReal (B*(prefixMinimax μ B)^2)) atTop := by
  apply oneCoinDual_le_liminf
  filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
  exact prefixMinimax_approximable μ hB

/-- Critical lower bound in the observed-prefix model. The sharp envelope
for the posterior is the remaining statistical hypothesis. -/
theorem prefixMinimax_critical
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    {α : ℝ} (hα : 0 < α)
    (hpost : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
        |wordPosterior μ (bandDirection r τ) n k| ≤ (1/α+ε)*√n) :
    ENNReal.ofReal (α/4) ≤
      liminf (fun B => ENNReal.ofReal (prefixMinimax μ B / modulus μ (1 / √B))) atTop := by
  apply critical_lower_of_posterior μ hinf hpos hdyad hα hpost
  filter_upwards [eventually_ge_atTop (0:ℝ)] with B hB
  exact ⟨Real.sqrt_nonneg _,prefixMinimax_approximable μ hB⟩

end ThresholdHC.SharpConstants
end

/-!
# Realizing finite trees and equality of the two minimax risks

Every finite tree gives a probability distribution on its terminal leaves.
An arbitrary earlier observation horizon is realized by cutting the tree.
The terminal output on an already completed leaf is deterministic. The
converse comparison uses conditional-mean truncation and holds in the limit
of unbounded horizons.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Classical
open ThresholdHC.Tier6 (Gap signMean)

private theorem finite_measure_spec {m : ℕ} (p : Fin m → ℝ) (hp : ∀ w, 0 ≤ p w)
    (ht : ∑ w, p w = 1) :
    let ν := Measure.sum fun w => ENNReal.ofReal (p w) • Measure.dirac w
    IsProbabilityMeasure ν ∧
    (∀ A : Set (Fin m), ν.real A = ∑ w, if w ∈ A then p w else 0) ∧
    (∀ g : Fin m → ℝ, (∀ w, 0 ≤ g w) →
      (∫⁻ w, ENNReal.ofReal (g w) ∂ν) = ENNReal.ofReal (∑ w, p w*g w)) := by
  classical
  intro ν
  have hn (A : Set (Fin m)) (w) : 0 ≤ if w ∈ A then p w else 0 := by
    split_ifs <;> simp [hp]
  have hν (A : Set (Fin m)) : ν A = ENNReal.ofReal (∑ w, if w ∈ A then p w else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => hn A w)]
    unfold ν
    rw [Measure.sum_apply_of_countable,tsum_fintype]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ A <;> simp [Measure.smul_apply,Set.indicator,hw]
  refine ⟨⟨by rw [hν]; simp [ht]⟩,fun A => ?_,fun g hg => ?_⟩
  · rw [Measure.real,hν,ENNReal.toReal_ofReal (sum_nonneg fun w _ => hn A w)]
  · rw [lintegral_fintype,ENNReal.ofReal_sum_of_nonneg
      (fun w _ => mul_nonneg (hp w) (hg w))]
    refine sum_congr rfl fun w _ => ?_
    rw [hν, ENNReal.ofReal_mul (hp w)]
    simp [mul_comm]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Word-law consistency and nonnegativity at all sign kernels, including
extreme conditional probabilities zero and one. -/
theorem wordLaw_valid {f : Gap → ℝ} (hf : Measurable f) (hv : ∀ d, f d ∈ Icc (0:ℝ) 1) :
    wordLaw μ f 0 0 = 1 ∧ (∀ n k, 0 ≤ wordLaw μ f n k) ∧
    (∀ n k, k ≤ n → wordLaw μ f (n+1) k + wordLaw μ f (n+1) (k+1) = wordLaw μ f n k) := by
  let h := fun d => 2*f d-1
  have hm : Measurable h := by unfold h; fun_prop
  have hb (d) : |h d| ≤ 1 := by unfold h; rw [abs_le]; constructor <;> linarith [(hv d).1,(hv d).2]
  have he : f = fun d => (1+1*h d)/2 := by funext d; unfold h; ring
  rw [he]
  refine ⟨wordLaw_tilt_root μ hm hb 1,?_,wordLaw_tilt_children μ hm hb 1⟩
  intro n k
  rw [wordLaw_tilt μ hm hb]
  exact mul_nonneg (wordProb_nonneg μ n k) (by linarith [(abs_le.mp (wordPosterior_bound μ hb n k)).1])

/-- Every finite adaptive tree experiment, at its own output and cost,
is realized in the measured-prefix model. -/
theorem finiteTreeRiskSet_subset_prefixRiskSet (B : ℝ) :
    finiteTreeRiskSet μ B ⊆ prefixRiskSet μ B := by
  rintro R ⟨hr,m,l,q,X,N,K,b,tree,h⟩
  let P := fun (f : Gap → ℝ) w => q w * ∏ j, wordLaw μ f (N w j) (K w j)
  let ν := fun f => Measure.sum (fun w => ENNReal.ofReal (P f w) • Measure.dirac w)
  let T := fun w => ∑ i, N w i
  have spec (f : Gap → ℝ) (hf : Measurable f) (hv : ∀ d, f d ∈ Icc (0:ℝ) 1) :
      IsProbabilityMeasure (ν f) ∧
      (∀ A : Set (Fin m), (ν f).real A = ∑ w, if w ∈ A then P f w else 0) ∧
      (∀ g : Fin m → ℝ, (∀ w, 0 ≤ g w) →
        (∫⁻ w, ENNReal.ofReal (g w) ∂ν f) = ENNReal.ofReal (∑ w, P f w*g w)) := by
    obtain ⟨hroot,hn,hadd⟩ := wordLaw_valid μ hf hv
    exact finite_measure_spec (P f)
      (fun w => mul_nonneg (tree.seed_nonneg zero_le_one w (mem_univ w))
        (prod_nonneg fun _ _ => hn _ _)) (tree.normalized _ hroot hadd)
  refine ⟨hr,Fin m,inferInstance,ν,T,X,?_,measurable_of_finite _,measurable_of_finite _,?_⟩
  · intro M _
    have cut := tree.cut zero_le_one le_rfl M
    simp only [Pi.zero_apply,sum_const_zero,zero_add] at cut
    obtain ⟨q',N',K',F,t',hc,hd⟩ := cut
    refine ⟨m,l,q',N',K',b,F,fun w => Measure.dirac (X w),t',measurable_of_finite _,?_⟩
    intro f hf hv C
    have read_eq (v) : C (F v) = min (T v:ℝ) (M:ℝ) := by
      unfold C T
      exact_mod_cast (hc v (mem_univ v)).2.1
    refine ⟨ae_of_all _ read_eq,?_⟩
    intro w A
    constructor
    · rw [(spec f hf hv).2.1 A]
      rw [← hd (wordLaw μ f) (wordLaw_valid μ hf hv).2.2 w (mem_univ _)]
      refine sum_congr rfl fun v _ => ?_
      by_cases hw : F v = w <;> simp [A,P,hw]
    · intro hw
      have ha : MeasurableSet A := Set.toFinite A |>.measurableSet
      have he : X =ᵐ[(ν f).restrict A] (fun _ => X w) := by
        filter_upwards [ae_restrict_mem ha] with v hv'
        change F v = w at hv'
        have ht : C (F v) < (M:ℝ) := hv' ▸ hw
        have hfix := (hc v (mem_univ v)).2.2 (by unfold C at ht; exact_mod_cast ht)
        exact congrArg X (hfix.symm.trans hv')
      rw [Measure.map_congr he,Measure.map_const,Measure.restrict_apply_univ]
  · intro f hf hv
    obtain ⟨hw,hx⟩ := h f hf hv
    obtain ⟨hν,_,hg⟩ := spec f hf hv
    refine ⟨hν,?_,?_⟩
    · rw [hg _ (fun w => Nat.cast_nonneg (T w))]
      apply ENNReal.ofReal_le_ofReal
      simpa only [T,P,Nat.cast_sum] using hw
    · rw [hg _ (fun w => sq_nonneg (X w-signMean μ f))]
      exact ENNReal.ofReal_le_ofReal hx

/-- At every nonnegative expected budget, arbitrary stopping times and
continuous output distributions give the same minimax infimum as the
class of all finite randomized trees. -/
theorem prefixMinimax_eq_finiteTreeMinimax {B : ℝ} (hB : 0 ≤ B) :
    prefixMinimax μ B = finiteTreeMinimax μ B := by
  apply le_antisymm
  · apply Real.sqrt_le_sqrt
    exact csInf_le_csInf (show BddBelow (prefixRiskSet μ B) from ⟨0,fun _ h => h.1⟩)
      ⟨_,finiteTreeRiskSet_quarter μ hB⟩ (finiteTreeRiskSet_subset_prefixRiskSet μ B)
  · exact le_of_sq_le_sq
      (finiteTreeMinimax_sq_le μ hB (sq_nonneg _) (prefixMinimax_approximable μ hB))
      (Real.sqrt_nonneg _)

end ThresholdHC.SharpConstants
end
