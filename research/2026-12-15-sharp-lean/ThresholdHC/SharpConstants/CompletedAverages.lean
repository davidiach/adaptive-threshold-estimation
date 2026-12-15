import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Completed averages under a hard budget

Deterministic part of the completed-averages lemma in §3.2 of the sharp
constants paper. Calls are indexed from zero. The first unfinished call
therefore has index `completedCount C b ω`. Costs can even be real-valued.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open Finset
variable {A : Type*}

/-- Largest number of whole calls paid for by a budget of `b`.
All results on this count assume a cost of at least one per call. -/
def completedCount (C : A → ℝ) (b : ℕ) (ω : ℕ → A) : ℕ :=
  Nat.findGreatest (fun k => (∑ i ∈ range k, C (ω i)) ≤ b) b

theorem completedCount_le (C : A → ℝ) (b : ℕ) (ω : ℕ → A) :
    completedCount C b ω ≤ b := Nat.findGreatest_le _

theorem completedCount_fits (C : A → ℝ) (b : ℕ) (ω : ℕ → A) :
    (∑ i ∈ range (completedCount C b ω), C (ω i)) ≤ b := by
  apply Nat.findGreatest_spec (P := fun k => (∑ i ∈ range k, C (ω i)) ≤ b)
    (Nat.zero_le _)
  simp

theorem le_completedCount {C : A → ℝ} (hC : ∀ a, 1 ≤ C a)
    {b k : ℕ} {ω : ℕ → A} (hfit : (∑ i ∈ range k, C (ω i)) ≤ b) :
    k ≤ completedCount C b ω := by
  have hk : (k : ℝ) ≤ b := calc
    _ = ∑ _i ∈ range k, (1 : ℝ) := by simp
    _ ≤ _ := (sum_le_sum (fun i _ => hC (ω i))).trans hfit
  exact Nat.le_findGreatest (by exact_mod_cast hk) hfit

theorem completedCount_two {C : A → ℝ} {N : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b) (ω : ℕ → A) :
    2 ≤ completedCount C b ω := by
  apply le_completedCount hC
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linarith [hN (ω 0), hN (ω 1), hC (ω 0)]

theorem completedCount_eq_iff {C : A → ℝ} (hC : ∀ a, 1 ≤ C a)
    (b k : ℕ) (ω : ℕ → A) :
    completedCount C b ω = k ↔
      (∑ i ∈ range k, C (ω i)) ≤ b ∧ (b : ℝ) < (∑ i ∈ range k, C (ω i)) + C (ω k) := by
  rw [← sum_range_succ]
  constructor
  · rintro rfl
    refine ⟨completedCount_fits _ _ _, ?_⟩
    exact lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (le_completedCount hC h))
  · rintro ⟨hf, hn⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_completedCount hC hf)
    apply hn.not_ge
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono h) ?_)
      (completedCount_fits C b ω)
    intro i _ _
    linarith [hC (ω i)]

/-- Average over all ordered pairs of distinct indices in `range k`. -/
def orderedPairMean (k : ℕ) (F : ℕ → ℕ → ℝ) : ℝ :=
  (∑ i ∈ range k, ∑ j ∈ (range k).erase i, F i j) / ((k : ℝ) * (k - 1))

theorem orderedPairMean_fst {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    orderedPairMean k (fun i _ => f i) = (∑ i ∈ range k, f i) / k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (k : ℝ) ≠ 0 := by linarith
  have hs : ∀ i ∈ range k, (∑ _j ∈ (range k).erase i, f i) = ((k : ℝ) - 1) * f i := by
    intro i hi
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, card_range, Nat.cast_sub (by omega),
      Nat.cast_one]
  unfold orderedPairMean
  rw [sum_congr rfl hs, ← mul_sum]
  field_simp

theorem orderedPairMean_const {k : ℕ} (hk : 2 ≤ k) (a : ℝ) :
    orderedPairMean k (fun _ _ => a) = a := by
  rw [orderedPairMean_fst hk (fun _ => a)]
  have h0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp [h0]

private theorem budget_diagonal {k : ℕ} (hk : 2 ≤ k) (D : ℕ → ℝ) :
    ((∑ i ∈ range k, D i) / k) ^ 2 ≤
      orderedPairMean k (fun i j => D i * D j) +
      (∑ i ∈ range k, D i ^ 2) / ((k : ℝ) * (k - 1)) := by
  have hs : ∀ i ∈ range k, (∑ j ∈ (range k).erase i, D i * D j) + D i ^ 2 =
      D i * (∑ j ∈ range k, D j) := by
    intro i hi
    rw [sq, mul_sum]
    exact sum_erase_add _ _ hi
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - 1 := by linarith
  have h0 : 0 < (k : ℝ) := by linarith
  unfold orderedPairMean
  rw [← add_div, ← sum_add_distrib, sum_congr rfl hs, ← sum_mul, div_pow, ← sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

private theorem budget_other_costs {b e t x y r : ℝ}
    (he : e < 1 / 4) (ht : 0 ≤ t) (hx : x ≤ b / 4) (hy : y ≤ b / 4)
    (hr : 0 ≤ r) (hover : b < r + x + y) :
    b * t ≤ t * r / (1 - 2 * e) + 2 * ((if e * b < x then t else 0) * r) +
       2 * (if e * b < y then t * r else 0) := by
  have hd : 0 < 1 - 2 * e := by linarith
  have hbase : 0 ≤ t * r / (1 - 2 * e) := by positivity
  have hlarge : b * t ≤ 2 * (t * r) := by
    nlinarith [mul_le_mul_of_nonneg_right (show b ≤ 2 * r by linarith) ht]
  split_ifs with h1 h2 h3
  · nlinarith [mul_nonneg ht hr]
  · linarith
  · linarith
  · simp only [zero_mul, mul_zero, add_zero]
    rw [le_div_iff₀ hd]
    have hsmall : b * (1 - 2 * e) ≤ r := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hsmall ht]

/-- Pathwise bound before integrating the four ordered-pair terms. The
last term keeps the cost of the unfinished call separate from the sample. -/
theorem budget_pathwise {k : ℕ} (hk : 2 ≤ k) (C D : ℕ → ℝ) {b η : ℝ}
    (hη : η < 1 / 4) (hC : ∀ i, 0 ≤ C i) (hN : ∀ i, C i ≤ b / 4)
    (hover : b < (∑ i ∈ range k, C i) + C k) :
    b * ((∑ i ∈ range k, D i) / k) ^ 2 ≤
      b * orderedPairMean k (fun i j => D i * D j) +
      orderedPairMean k (fun i j => D i ^ 2 * C j) / (1 - 2 * η) +
      2 * orderedPairMean k (fun i j => (if η * b < C i then D i ^ 2 else 0) * C j) +
      2 * (if η * b < C k then orderedPairMean k (fun i j => D i ^ 2 * C j) else 0) := by
  have hb : 0 ≤ b := by linarith [hC 0, hN 0]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 ≤ (k : ℝ) * (k - 1) := mul_nonneg (by positivity) (by linarith)
  have hi (i : ℕ) (hi : i ∈ range k) :=
    budget_other_costs hη (sq_nonneg (D i)) (hN i) (hN k)
      (show 0 ≤ ∑ j ∈ (range k).erase i, C j from sum_nonneg (fun j _ => hC j))
      (by rw [sum_erase_add _ _ hi]; exact hover)
  refine (mul_le_mul_of_nonneg_left (budget_diagonal hk D) hb).trans ?_
  rw [mul_add, add_assoc, add_assoc]
  refine add_le_add_right ?_ _
  have hs := sum_le_sum hi
  unfold orderedPairMean
  by_cases hu : η * b < C k
  · simp only [ite_eq_left hu, sum_add_distrib, ← mul_sum, ← sum_div] at hs ⊢
    convert div_le_div_of_nonneg_right hs hden using 1 <;> ring
  · simp only [ite_eq_right hu, mul_zero, add_zero, sum_add_distrib, ← mul_sum, ← sum_div] at hs ⊢
    convert div_le_div_of_nonneg_right hs hden using 1 <;> ring

end ThresholdHC.SharpConstants
end

/-!
# Exchangeability at the last completed call

On each cell `K = k`, the total cost of the first `k` calls and the next
call determine membership. Thus the cell, even intersected with any test
of the next call, is invariant under permutations of the first `k` calls.
This gives a direct proof of the ordered-pair identity in §3.2.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

theorem budget_integrable_ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) {E : Ω → Prop} [DecidablePred E]
    (hE : MeasurableSet {ω | E ω}) :
    Integrable (fun ω => if E ω then f ω else 0) P := by
  convert hf.indicator hE using 1
  funext ω
  by_cases h : E ω <;> simp [h]

theorem budget_integral_perm (μ : Measure A) [IsProbabilityMeasure μ] (σ : Equiv.Perm ℕ)
    {f : (ℕ → A) → ℝ} (hf : Measurable f) :
    (∫ ω, f (ω ∘ σ) ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      ∫ ω, f ω ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  rw [← integral_map (show Measurable (fun ω : ℕ → A => ω ∘ σ) by fun_prop).aemeasurable
      hf.aestronglyMeasurable]
  simp only [Function.comp_def]
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) σ.injective]

theorem budget_integral_eval (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → ℝ} (hf : Measurable f) (i : ℕ) :
    (∫ ω, f (ω i) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ x, f x ∂μ := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable,
    Measure.infinitePi_map_eval]

theorem budget_pair_integral {f g : A → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf' : Integrable f μ) (hg' : Integrable g μ)
    {i j : ℕ} (hij : i ≠ j) :
    Integrable (fun ω => f (ω i) * g (ω j)) 𝓟 ∧
    (∫ ω, f (ω i) * g (ω j) ∂𝓟) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hi : iIndepFun (fun i (ω : ℕ → A) => ω i) 𝓟 :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have h : IndepFun (fun ω => f (ω i)) (fun ω => g (ω j)) 𝓟 := (hi.indepFun hij).comp hf hg
  have hu := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable hf'
  have hv := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).integrable_comp_of_integrable hg'
  refine ⟨h.integrable_mul hu hv, ?_⟩
  rw [h.integral_fun_mul_eq_mul_integral hu.aestronglyMeasurable hv.aestronglyMeasurable,
    budget_integral_eval μ hf, budget_integral_eval μ hg]

private theorem budget_perm_pair {k i j : ℕ} (hk : 2 ≤ k) (hi : i < k)
    (hj : j < k) (hne : j ≠ i) :
    ∃ σ : Equiv.Perm ℕ, σ 0 = i ∧ σ 1 = j ∧ ∀ l, k ≤ l → σ l = l := by
  let r := Equiv.swap 0 i
  have hr {l : ℕ} (hl : k ≤ l) : r l = l :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hrj : r j < k := by
    simp only [r, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hne' : 0 ≠ r j := by
    rw [show r j = Equiv.swap 0 i j from rfl, Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨(Equiv.swap 1 (r j)).trans r, ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : ℕ) ≠ 1) hne']
    exact Equiv.swap_apply_left _ _
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self _ _ _
  · intro l hl
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega : l ≠ 1) (by omega : l ≠ r j)]
    exact hr hl

omit [MeasurableSpace A] in
private theorem budget_prefix_perm (C : A → ℝ) (ω : ℕ → A) {k : ℕ}
    (σ : Equiv.Perm ℕ) (hσ : ∀ l, k ≤ l → σ l = l) :
    (∑ l ∈ range k, C ((ω ∘ σ) l)) = ∑ l ∈ range k, C (ω l) := by
  refine sum_equiv σ (fun l => ?_) (fun _ _ => rfl)
  simp only [mem_range]
  by_cases hl : l < k
  · refine iff_of_true hl (lt_of_not_ge (fun h => ?_))
    have := σ.injective (hσ _ h)
    omega
  · rw [hσ l (by omega)]

theorem completedCount_cell_measurable {C : A → ℝ} (hC : ∀ a, 1 ≤ C a)
    (hm : Measurable C) (b k : ℕ) : MeasurableSet {ω | completedCount C b ω = k} := by
  simp_rw [completedCount_eq_iff hC]
  have hs : Measurable (fun ω : ℕ → A => ∑ i ∈ range k, C (ω i)) := by fun_prop
  exact (measurableSet_le hs measurable_const).inter
    (measurableSet_lt measurable_const (hs.add (hm.comp (measurable_pi_apply k))))

private theorem budget_cell_pair {C f g : A → ℝ} {b k : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hm : Measurable C) (hk : 2 ≤ k)
    (hf : Measurable f) (hg : Measurable g) (hf' : Integrable f μ) (hg' : Integrable g μ)
    {P : A → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    let E := fun ω => completedCount C b ω = k ∧ P (ω k)
    Integrable (fun ω => if E ω then
      orderedPairMean k (fun i j => f (ω i) * g (ω j)) else 0) 𝓟 ∧
    (∫ ω, (if E ω then orderedPairMean k (fun i j => f (ω i) * g (ω j)) else 0) ∂𝓟) =
      ∫ ω, (if E ω then f (ω 0) * g (ω 1) else 0) ∂𝓟 := by
  intro E
  have hE : MeasurableSet {ω | E ω} :=
    (completedCount_cell_measurable hC hm b k).inter ((measurable_pi_apply k) hP)
  let Y := fun (i j : ℕ) (ω : ℕ → A) => if E ω then f (ω i) * g (ω j) else 0
  have hY (i : ℕ) (_ : i ∈ range k) (j : ℕ) (hj : j ∈ (range k).erase i) :
      Integrable (Y i j) 𝓟 :=
    budget_integrable_ite (budget_pair_integral hf hg hf' hg' (mem_erase.mp hj).1.symm).1 hE
  have hI (i : ℕ) (hi : i ∈ range k) (j : ℕ) (hj : j ∈ (range k).erase i) :
      (∫ ω, Y i j ω ∂𝓟) = ∫ ω, Y 0 1 ω ∂𝓟 := by
    obtain ⟨hne, hj'⟩ := mem_erase.mp hj
    obtain ⟨σ, h0, h1, hσ⟩ := budget_perm_pair hk (mem_range.mp hi) (mem_range.mp hj') hne
    have hmY : Measurable (Y 0 1) := Measurable.ite hE (by fun_prop) measurable_const
    rw [← budget_integral_perm μ σ hmY]
    apply integral_congr_ae
    refine ae_of_all _ (fun ω => ?_)
    simp only [Y, E, completedCount_eq_iff hC, budget_prefix_perm C ω σ hσ]
    simp only [Function.comp_apply, h0, h1, hσ k le_rfl]
  have hfun : (fun ω => if E ω then orderedPairMean k (fun i j => f (ω i) * g (ω j)) else 0) =
      fun ω => orderedPairMean k (fun i j => Y i j ω) := by
    funext ω
    by_cases h : E ω <;> simp [Y, h, orderedPairMean]
  rw [hfun]
  have hs (i : ℕ) (hi : i ∈ range k) :=
    integrable_finsetSum _ (hY i hi)
  constructor
  · exact (integrable_finsetSum _ hs).div_const _
  · unfold orderedPairMean
    rw [integral_div, integral_finsetSum _ hs, ← orderedPairMean_const hk (∫ ω, Y 0 1 ω ∂𝓟)]
    unfold orderedPairMean
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [integral_finsetSum _ (hY i hi)]
    exact sum_congr rfl (hI i hi)

omit [MeasurableSpace A] in
theorem budget_cell_partition {C : A → ℝ} {b : ℕ} {N : ℝ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b)
    (P : A → Prop) [DecidablePred P] (F : ℕ → (ℕ → A) → ℝ) :
    (fun ω => if P (ω (completedCount C b ω)) then F (completedCount C b ω) ω else 0) =
      fun ω => ∑ k ∈ Icc 2 b, if completedCount C b ω = k ∧ P (ω k) then F k ω else 0 := by
  funext ω
  rw [sum_eq_single_of_mem (completedCount C b ω)
    (mem_Icc.mpr ⟨completedCount_two hC hN hb ω, completedCount_le C b ω⟩)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]

/-- Exchangeability with an optional test of the unfinished call. The
test is useful even though the estimator never observes its result. -/
theorem budget_exchange {C f g : A → ℝ} {N : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b)
    (hm : Measurable C) (hf : Measurable f) (hg : Measurable g)
    (hf' : Integrable f μ) (hg' : Integrable g μ)
    {P : A → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    let K := completedCount C b
    let U := fun ω => orderedPairMean (K ω) (fun i j => f (ω i) * g (ω j))
    Integrable (fun ω => if P (ω (K ω)) then U ω else 0) 𝓟 ∧
    (∫ ω, (if P (ω (K ω)) then U ω else 0) ∂𝓟) =
      ∫ ω, (if P (ω (K ω)) then f (ω 0) * g (ω 1) else 0) ∂𝓟 := by
  dsimp only
  rw [budget_cell_partition hC hN hb P
        (fun k ω => orderedPairMean k (fun i j => f (ω i) * g (ω j))),
      budget_cell_partition hC hN hb P (fun _ ω => f (ω 0) * g (ω 1))]
  have hcell k (hk : k ∈ Icc 2 b) :=
    budget_cell_pair (b := b) hC hm (mem_Icc.mp hk).1 hf hg hf' hg' hP
  have hu := fun k hk => (hcell k hk).1
  have hv (k : ℕ) (_ : k ∈ Icc 2 b) : Integrable
      (fun ω => if completedCount C b ω = k ∧ P (ω k) then f (ω 0) * g (ω 1) else 0) 𝓟 := by
    refine budget_integrable_ite (budget_pair_integral hf hg hf' hg' (by decide : (0 : ℕ) ≠ 1)).1 ?_
    exact (completedCount_cell_measurable hC hm b k).inter ((measurable_pi_apply k) hP)
  refine ⟨integrable_finsetSum _ hu, ?_⟩
  rw [integral_finsetSum _ hu, integral_finsetSum _ hv]
  exact sum_congr rfl fun k hk => (hcell k hk).2

/-- The expected ordered-pair statistic of the completed calls factors
as the two single-call means. -/
theorem budget_pair_mean {C f g : A → ℝ} {N : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b)
    (hm : Measurable C) (hf : Measurable f) (hg : Measurable g)
    (hf' : Integrable f μ) (hg' : Integrable g μ) :
    let U := fun ω => orderedPairMean (completedCount C b ω) (fun i j => f (ω i) * g (ω j))
    Integrable U 𝓟 ∧ (∫ ω, U ω ∂𝓟) = (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have h := budget_exchange (P := fun _ => True) hC hN hb hm hf hg hf' hg'
    (by simp)
  simp only [ite_true] at h
  exact ⟨h.1, h.2.trans (budget_pair_integral hf hg hf' hg' (by decide : (0 : ℕ) ≠ 1)).2⟩

/-- Exact unbiasedness under arbitrary within-call cost/score dependence. -/
theorem completed_average_mean {C Z : A → ℝ} {N : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b)
    (hm : Measurable C) (hZ : Measurable Z) (hZ' : Integrable Z μ) :
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
    Integrable avg 𝓟 ∧ (∫ ω, avg ω ∂𝓟) = ∫ x, Z x ∂μ := by
  have h := budget_pair_mean hC hN hb hm hZ measurable_const hZ' (integrable_const 1)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  simp_rw [orderedPairMean_fst (completedCount_two hC hN hb _)] at h
  exact h

end ThresholdHC.SharpConstants
end

/-!
# The cost of the unfinished call

We drop the second cost from the fit test, then swap that coordinate with
the next call. The indicator of a large duration now depends on the second
call alone. The remaining cost factors sum to at most the budget plus one
full cost, pointwise. This replaces the Wald step in §3.2.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset

private theorem budget_paid_le {N b : ℝ} (hb : 0 ≤ b) (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hN : ∀ i, C i ≤ N) (n : ℕ) :
    (∑ k ∈ range n, if (∑ i ∈ range k, C i) ≤ b then C k else 0) ≤ b + N := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    linarith [hC 0, hN 0]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : (∑ i ∈ range n, C i) ≤ b
    · rw [ite_eq_left h]
      refine add_le_add (le_trans (sum_le_sum ?_) h) (hN n)
      intro i _
      split <;> first | exact le_rfl | exact hC _
    · rw [ite_eq_right h, add_zero]
      exact ih

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

/-- A measurable statistic insensitive to coordinate 1 is independent of it. -/
private theorem budget_indep_one {Y : (ℕ → A) → ℝ} (hY : Measurable Y)
    (he : ∀ ω ω', (∀ i, i ≠ 1 → ω i = ω' i) → Y ω = Y ω') :
    IndepFun Y (fun ω => ω 1) 𝓟 := by
  have hi : iIndepFun (fun i (ω : ℕ → A) => ω i) 𝓟 :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  let S := {i : ℕ | i ≠ 1}
  let j : ℕ → S := fun i => if h : i = 1 then ⟨0, by decide⟩ else ⟨i, h⟩
  let G := fun (w : S → A) => Y (fun i => w (j i))
  have hg : Measurable G := hY.comp (Measurable.of_eval (fun i => measurable_pi_apply (j i)))
  have heq : Y = G ∘ (fun (ω : ℕ → A) (i : S) => ω i) := by
    funext ω
    apply he
    intro i hi
    simp [j, hi]
  rw [heq]
  have h := hi.indepFun_set S {1} (by simp [Set.disjoint_left, S])
    (fun i => measurable_pi_apply i)
  exact h.comp hg (measurable_pi_apply (⟨1, by simp⟩ : ({1} : Set ℕ)))

private theorem budget_drop_cost {C F : A → ℝ} {b k : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hm : Measurable C) (hc : Integrable C μ)
    (hF : Measurable F) (hf : Integrable F μ) (h0 : ∀ a, 0 ≤ F a)
    {P : A → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) (hk : 2 ≤ k) :
    let V := fun ω : ℕ → A =>
      if (∑ i ∈ range k, if i = 1 then 0 else C (ω i)) ≤ b then F (ω 0) * C (ω k) else 0
    Integrable V 𝓟 ∧
    (∫ ω, (if completedCount C b ω = k ∧ P (ω k) then F (ω 0) * C (ω 1) else 0) ∂𝓟) ≤
      (∫ ω, V ω ∂𝓟) * (∫ x, (if P x then (1 : ℝ) else 0) ∂μ) := by
  intro V
  have hs : Measurable (fun ω : ℕ → A => ∑ i ∈ range k, if i = 1 then 0 else C (ω i)) := by
    refine Finset.measurable_fun_sum _ (fun i _ => ?_)
    by_cases h : i = 1 <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have hv : Measurable V := Measurable.ite (measurableSet_le hs measurable_const)
    (by fun_prop) measurable_const
  have hv' : Integrable V 𝓟 := budget_integrable_ite
    (budget_pair_integral hF hm hf hc (by omega : 0 ≠ k)).1 (measurableSet_le hs measurable_const)
  refine ⟨hv', ?_⟩
  let I := fun x => if P x then (1 : ℝ) else 0
  have hI : Measurable I := Measurable.ite hP measurable_const measurable_const
  have hI' : Integrable I μ := budget_integrable_ite (integrable_const 1) hP
  have hi : IndepFun V (fun ω => I (ω 1)) 𝓟 := by
    refine (budget_indep_one hv ?_).comp measurable_id hI
    intro ω ω' he
    have hh : (∑ i ∈ range k, if i = 1 then 0 else C (ω i)) =
        ∑ i ∈ range k, if i = 1 then 0 else C (ω' i) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = 1
      · simp [h]
      · rw [he i h]
    unfold V
    rw [hh, he 0 (by decide), he k (by omega)]
  have hi' := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 1).integrable_comp_of_integrable hI'
  have heq : (∫ ω, V ω * I (ω 1) ∂𝓟) = (∫ ω, V ω ∂𝓟) * (∫ x, I x ∂μ) := by
    rw [hi.integral_fun_mul_eq_mul_integral hv'.aestronglyMeasurable hi'.aestronglyMeasurable,
      budget_integral_eval μ hI]
  rw [← heq]
  let E := fun ω => completedCount C b ω = k ∧ P (ω k)
  have hE : MeasurableSet {ω | E ω} :=
    (completedCount_cell_measurable hC hm b k).inter ((measurable_pi_apply k) hP)
  let Y := fun ω => if E ω then F (ω 0) * C (ω 1) else 0
  have hY : Measurable Y := Measurable.ite hE (by fun_prop) measurable_const
  have hY' : Integrable Y 𝓟 := budget_integrable_ite
    (budget_pair_integral hF hm hf hc (by decide : (0 : ℕ) ≠ 1)).1 hE
  let σ := Equiv.swap 1 k
  have hp : MeasurePreserving (fun ω : ℕ → A => ω ∘ σ) 𝓟 𝓟 :=
    ⟨by fun_prop, Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => μ) σ.injective⟩
  rw [← budget_integral_perm μ σ hY]
  refine integral_mono (hp.integrable_comp_of_integrable hY') (hi.integrable_mul hv' hi') ?_
  intro ω
  change Y (ω ∘ σ) ≤ V ω * I (ω 1)
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by omega)
  have hσ1 : σ 1 = k := Equiv.swap_apply_left _ _
  have hσk : σ k = 1 := Equiv.swap_apply_right _ _
  by_cases h : E (ω ∘ σ)
  · have hh := (completedCount_eq_iff hC b k (ω ∘ σ)).mp h.1
    have hfit : (∑ i ∈ range k, if i = 1 then 0 else C (ω i)) ≤ b := by
      refine le_trans (sum_le_sum ?_) hh.1
      intro i hi
      by_cases he : i = 1
      · rw [ite_eq_left he]
        exact le_trans zero_le_one (hC _)
      · have hai : σ i = i := Equiv.swap_apply_of_ne_of_ne he (mem_range.mp hi).ne
        rw [ite_eq_right he, Function.comp_apply, hai]
    have hP1 : P (ω 1) := by simpa only [Function.comp_apply, hσk] using h.2
    simp only [Y, h, ite_true, V, hfit, I, hP1, Function.comp_apply, hσ0, hσ1, mul_one, le_refl]
  · rw [show Y (ω ∘ σ) = 0 by simp [Y, h]]
    have hc0 := le_trans zero_le_one (hC (ω k))
    have hf0 := h0 (ω 0)
    unfold V I
    split_ifs <;> positivity

/-- Uniform overshoot bound for a nonnegative integrable score factor.
The test `P` may depend on the entire unfinished call. -/
theorem budget_overflow {C F : A → ℝ} {N : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b)
    (hm : Measurable C) (hc : Integrable C μ)
    (hF : Measurable F) (hf : Integrable F μ) (h0 : ∀ a, 0 ≤ F a)
    {P : A → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) :
    let K := completedCount C b
    let U := fun ω => orderedPairMean (K ω) (fun i j => F (ω i) * C (ω j))
    Integrable (fun ω => if P (ω (K ω)) then U ω else 0) 𝓟 ∧
    (∫ ω, (if P (ω (K ω)) then U ω else 0) ∂𝓟) ≤
      (∫ x, (if P x then (1 : ℝ) else 0) ∂μ) * (∫ x, F x ∂μ) * (b + N) := by
  have he := budget_exchange hC hN hb hm hF hm hf hc hP
  refine ⟨he.1, he.2.trans_le ?_⟩
  let V := fun (k : ℕ) (ω : ℕ → A) =>
      if (∑ i ∈ range k, if i = 1 then 0 else C (ω i)) ≤ b then F (ω 0) * C (ω k) else 0
  have hh (k : ℕ) (hk : k ∈ Icc 2 b) :=
    budget_drop_cost (b := b) hC hm hc hF hf h0 hP (mem_Icc.mp hk).1
  have hv (k : ℕ) (hk : k ∈ Icc 2 b) : Integrable (V k) 𝓟 := (hh k hk).1
  have hu (k : ℕ) (_ : k ∈ Icc 2 b) : Integrable
      (fun ω => if completedCount C b ω = k ∧ P (ω k) then F (ω 0) * C (ω 1) else 0) 𝓟 := by
    refine budget_integrable_ite (budget_pair_integral hF hm hf hc (by decide : (0 : ℕ) ≠ 1)).1 ?_
    exact (completedCount_cell_measurable hC hm b k).inter ((measurable_pi_apply k) hP)
  have hsum (ω : ℕ → A) : (∑ k ∈ Icc 2 b, V k ω) ≤ F (ω 0) * (b + N) := by
    let W := fun i : ℕ => if i = 1 then 0 else C (ω i)
    have hW (i : ℕ) : 0 ≤ W i := by
      unfold W
      split
      · exact le_rfl
      · exact le_trans zero_le_one (hC _)
    have hWN (i : ℕ) : W i ≤ N := by
      unfold W
      split
      · linarith [hC (ω 0), hN (ω 0)]
      · exact hN _
    refine le_trans ?_
      (mul_le_mul_of_nonneg_left (budget_paid_le (b := b) (by positivity) W hW hWN (b + 1))
        (h0 (ω 0)))
    rw [mul_sum]
    have hsub : Icc 2 b ⊆ range (b + 1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · refine sum_le_sum fun i hi => ?_
      have hi' := (mem_Icc.mp hi).1
      rw [show W i = C (ω i) from ite_eq_right (by omega : i ≠ 1)]
      simp only [V, W, mul_ite, mul_zero, le_refl]
    · intro i _ _
      apply mul_nonneg (h0 _)
      split
      · exact hW i
      · exact le_rfl
  have hfi : Integrable (fun ω : ℕ → A => F (ω 0)) 𝓟 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).integrable_comp_of_integrable hf
  have hi := integral_mono (integrable_finsetSum _ hv) (hfi.mul_const (b + N)) hsum
  rw [integral_mul_const, budget_integral_eval μ hF] at hi
  rw [budget_cell_partition hC hN hb P (fun _ ω => F (ω 0) * C (ω 1)),
    integral_finsetSum _ hu]
  refine le_trans (sum_le_sum (fun k hk => (hh k hk).2)) ?_
  rw [← sum_mul, ← integral_finsetSum _ hv, mul_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left hi (integral_nonneg (fun x => ?_))
  split <;> norm_num

end ThresholdHC.SharpConstants
end

/-!
# Completed averages, §3.2

Sharp variance control and exact unbiasedness for iid calls. The one-call
space and its law may vary with the budget. The independence assumption is
built into the product measure on streams, and there is no restriction on
the dependence of the cost and score of the same call.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

private theorem budget_centered {C D : A → ℝ} {N η : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b) (hη : η < 1 / 4)
    (hm : Measurable C) (hD : Measurable D) (hD' : MemLp D 2 μ)
    (hzero : (∫ x, D x ∂μ) = 0) :
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), D (ω i)) / (K ω : ℝ)
    let v := ∫ x, D x ^ 2 ∂μ
    let c := ∫ x, C x ∂μ
    let p := ∫ x, (if η * b < C x then (1 : ℝ) else 0) ∂μ
    MemLp avg 2 𝓟 ∧
    b * (∫ ω, avg ω ^ 2 ∂𝓟) ≤ v * c / (1 - 2 * η) +
      2 * c * (∫ x, (if η * b < C x then D x ^ 2 else 0) ∂μ) + 2 * p * v * (b + N) := by
  intro K avg v c p
  let P := fun x => η * b < C x
  let F := fun x => D x ^ 2
  let G := fun x => if P x then F x else 0
  have hc : Integrable C μ :=
    .of_mem_Icc 1 N hm.aemeasurable (ae_of_all _ (fun x => ⟨hC x, hN x⟩))
  have hd := hD'.integrable (by norm_num)
  have hP : MeasurableSet {x | P x} := measurableSet_lt measurable_const hm
  have hF : Measurable F := hD.pow_const 2
  have hG : Measurable G := Measurable.ite hP hF measurable_const
  have hf : Integrable F μ := hD'.integrable_sq
  have hg : Integrable G μ := budget_integrable_ite hf hP
  have ha : Integrable avg 𝓟 := (completed_average_mean hC hN hb hm hD hd).1
  let R := fun ω => orderedPairMean (K ω) (fun i j => D (ω i) * D (ω j))
  let U := fun ω => orderedPairMean (K ω) (fun i j => F (ω i) * C (ω j))
  let T := fun ω => orderedPairMean (K ω) (fun i j => G (ω i) * C (ω j))
  let W := fun ω => if P (ω (K ω)) then U ω else 0
  have hR : Integrable R 𝓟 ∧ (∫ ω, R ω ∂𝓟) = 0 := by
    have h := budget_pair_mean hC hN hb hm hD hD hd hd
    exact ⟨h.1, by rw [show (∫ ω, R ω ∂𝓟) = _ from h.2, hzero, zero_mul]⟩
  have hU : Integrable U 𝓟 ∧ (∫ ω, U ω ∂𝓟) = v * c :=
    budget_pair_mean hC hN hb hm hF hm hf hc
  have hT : Integrable T 𝓟 ∧ (∫ ω, T ω ∂𝓟) = (∫ x, G x ∂μ) * c :=
    budget_pair_mean hC hN hb hm hG hm hg hc
  have hW : Integrable W 𝓟 ∧ (∫ ω, W ω ∂𝓟) ≤ p * v * (b + N) :=
    budget_overflow hC hN hb hm hc hF hf (fun _ => sq_nonneg _) hP
  let H := fun ω => b * R ω + U ω / (1 - 2 * η) + 2 * T ω + 2 * W ω
  have h1 := hR.1.const_mul (b : ℝ)
  have h2 := hU.1.div_const (1 - 2 * η)
  have h3 := hT.1.const_mul 2
  have h4 := hW.1.const_mul 2
  have h12 : Integrable (fun ω => b * R ω + U ω / (1 - 2 * η)) 𝓟 := h1.add h2
  have h123 : Integrable (fun ω => b * R ω + U ω / (1 - 2 * η) + 2 * T ω) 𝓟 := h12.add h3
  have hH : Integrable H 𝓟 := h123.add h4
  have hpath (ω : ℕ → A) : b * avg ω ^ 2 ≤ H ω :=
    budget_pathwise (completedCount_two hC hN hb ω) (fun i => C (ω i)) (fun i => D (ω i))
      hη (fun i => le_trans zero_le_one (hC _)) (fun i => by linarith [hN (ω i)])
      ((completedCount_eq_iff hC b (K ω) ω).mp rfl).2
  have hint : Integrable (fun ω => b * avg ω ^ 2) 𝓟 := by
    refine hH.mono' ((ha.aestronglyMeasurable.pow 2).const_mul _) (ae_of_all _ (fun ω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpath ω
  have hb' : (0 : ℝ) < b := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    linarith [hC x, hN x]
  refine ⟨(memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hb'.ne') _).mp hint), ?_⟩
  have hi := integral_mono hint hH hpath
  rw [integral_const_mul] at hi
  refine hi.trans ?_
  unfold H
  rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_div, integral_const_mul, integral_const_mul, hR.2, hU.2, hT.2]
  change _ ≤ v * c / (1 - 2 * η) + 2 * c * (∫ x, G x ∂μ) + 2 * p * v * (b + N)
  linarith only [hW.2]

/-- Completed-averages lemma. The integer budget `b` includes the last
flip, and the maximum is taken only over calls paid in full. An arbitrary
one-call probability law supplies both measurable observables. The second
moment is proved finite before the real-valued variance is bounded. -/
theorem completed_averages {C Z : A → ℝ} {N η : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b) (hη : η < 1 / 4)
    (hm : Measurable C) (hZ : Measurable Z) (hZ' : MemLp Z 2 μ) :
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
    let m := ∫ x, Z x ∂μ
    let v := variance Z μ
    let c := ∫ x, C x ∂μ
    let p := μ.real {x | η * b < C x}
    MemLp avg 2 𝓟 ∧ (∫ ω, avg ω ∂𝓟) = m ∧
    b * variance avg 𝓟 ≤ v * c / (1 - 2 * η) +
      2 * c * (∫ x, (if η * b < C x then (Z x - m) ^ 2 else 0) ∂μ) +
      2 * p * v * (b + N) := by
  intro K avg m v c p
  let D := fun x => Z x - m
  have hD : Measurable D := hZ.sub measurable_const
  have hD' : MemLp D 2 μ := hZ'.sub (memLp_const m)
  have hz := hZ'.integrable (by norm_num)
  have hzero : (∫ x, D x ∂μ) = 0 := by
    unfold D
    rw [integral_sub hz (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self _
  have hmean : Integrable avg 𝓟 ∧ (∫ ω, avg ω ∂𝓟) = m := completed_average_mean hC hN hb hm hZ hz
  have h := budget_centered hC hN hb hη hm hD hD' hzero
  have heq : (fun ω => (∑ i ∈ range (K ω), D (ω i)) / (K ω : ℝ)) = fun ω => avg ω - m := by
    funext ω
    have hk : (K ω : ℝ) ≠ 0 := by
      have hh : 2 ≤ K ω := completedCount_two hC hN hb ω
      exact_mod_cast (show K ω ≠ 0 by omega)
    simp only [D, avg, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hk]
  have hp : (∫ x, (if η * b < C x then (1 : ℝ) else 0) ∂μ) = p := by
    have hP : MeasurableSet {x | η * b < C x} := measurableSet_lt measurable_const hm
    unfold p
    rw [← integral_indicator_one hP]
    exact integral_congr_ae (ae_of_all _ (fun x => by
      by_cases hh : η * b < C x <;> simp [hh]))
  dsimp only at h
  change MemLp (fun ω => (∑ i ∈ range (K ω), D (ω i)) / (K ω : ℝ)) 2 𝓟 ∧ _ at h
  rw [heq, hp] at h
  have hh (ω : ℕ → A) :
      (∑ i ∈ range (completedCount C b ω), D (ω i)) / (completedCount C b ω : ℝ) = avg ω - m :=
    congrFun heq ω
  simp_rw [hh] at h
  refine ⟨?_, hmean.2, ?_⟩
  · convert h.1.add (memLp_const m) using 1
    ext ω
    simp
  · unfold v
    rw [variance_eq_integral hmean.1.aemeasurable, variance_eq_integral hZ.aemeasurable, hmean.2]
    exact h.2

end ThresholdHC.SharpConstants
end

/-!
# From a completed average to a clipped estimate

The bound keeps the cost and score of a single call jointly distributed.
It holds for every target in the unit interval, including the endpoints.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

private theorem clipped_bias_variance {X : A → ℝ} (hX : MemLp X 2 μ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, (max 0 (min 1 (X x + 1/2)) - θ) ^ 2 ∂μ) ≤
      variance X μ + ((∫ x, X x ∂μ) + 1/2 - θ) ^ 2 := by
  let d := 1/2 - θ
  let Y := fun x => X x + d
  have hY : MemLp Y 2 μ := hX.add (memLp_const d)
  have he : (∫ x, Y x ^ 2 ∂μ) = variance X μ + ((∫ x, X x ∂μ) + 1/2 - θ) ^ 2 := by
    have h := variance_eq_sub hY
    change variance (fun x => X x + d) μ = (∫ x, Y x ^ 2 ∂μ) - (∫ x, X x + d ∂μ) ^ 2 at h
    rw [variance_add_const hX.aestronglyMeasurable, integral_add (hX.integrable (by norm_num))
      (integrable_const d), integral_const, probReal_univ, one_smul] at h
    unfold d at h
    linarith
  rw [← he]
  have hle (x : A) : (max 0 (min 1 (X x + 1/2)) - θ) ^ 2 ≤ Y x ^ 2 := by
    have hd : Y x = X x + 1/2 - θ := by unfold Y d; ring
    rw [hd]
    rcases le_total (X x + 1/2) 0 with h|h
    · rw [max_eq_left ((min_le_right _ _).trans h), zero_sub, neg_sq]
      nlinarith [hθ.1]
    · rw [max_eq_right (le_min zero_le_one h)]
      rcases le_total (X x + 1/2) 1 with h'|h'
      · rw [min_eq_right h']
      · rw [min_eq_left h']
        nlinarith [hθ.2]
  have hm : AEMeasurable (fun x => max 0 (min 1 (X x + 1/2)) - θ) μ :=
    (aemeasurable_const.max (aemeasurable_const.min (hX.aemeasurable.add_const _))).sub_const _
  refine integral_mono (hY.integrable_sq.mono' (hm.aestronglyMeasurable.pow 2) ?_) hY.integrable_sq hle
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle x

/-- Finite-budget bound for the actual clipped estimate, including bias. -/
theorem completed_clipped_mse {C Z : A → ℝ} {N η θ : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4 * N ≤ b) (hη : η < 1 / 4)
    (hm : Measurable C) (hZ : Measurable Z) (hZ' : MemLp Z 2 μ)
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
    let m := ∫ x, Z x ∂μ
    let v := variance Z μ
    let c := ∫ x, C x ∂μ
    let p := μ.real {x | η * b < C x}
    b * (∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ) ^ 2 ∂𝓟) ≤
      v * c / (1 - 2 * η) + 2 * c * (∫ x, (if η * b < C x then (Z x - m) ^ 2 else 0) ∂μ) +
      2 * p * v * (b + N) + b * (m + 1/2 - θ) ^ 2 := by
  have h := completed_averages hC hN hb hη hm hZ hZ'
  refine le_trans (mul_le_mul_of_nonneg_left (clipped_bias_variance h.1 hθ) (Nat.cast_nonneg b)) ?_
  rw [mul_add, h.2.1]
  exact add_le_add_left h.2.2 _

end ThresholdHC.SharpConstants
end

/-!
# Truncating a square-integrable unbiased call

The hard-budget construction in §8 uses call cost min(T,N) and score
Z on T ≤ N, zero otherwise. The final bound uses only the law of (T,Z²),
so that sign-invariant even moments can be used uniformly.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

/-- A scaled Young inequality integrated over the discarded tail. -/
theorem budget_truncation_bias {T Z : A → ℝ} {N t : ℝ} (hT : ∀ x, 1 ≤ T x)
    (ht : Measurable T) (hi : Integrable T μ) (hz : MemLp Z 2 μ)
    (hN : 0 < N) (hle : t ≤ N) :
    let Y := fun x => if T x ≤ N then Z x else 0
    N * ((∫ x, Y x ∂μ) - (∫ x, Z x ∂μ)) ^ 2 ≤
      (∫ x, T x ∂μ) * (∫ x, (if t < T x then Z x ^ 2 else 0) ∂μ) := by
  intro Y
  let W := ∫ x, T x ∂μ
  let m := (∫ x, Y x ∂μ) - (∫ x, Z x ∂μ)
  let r := N * m / W
  let G := fun x => if t < T x then Z x ^ 2 else 0
  have hw : 0 < W := by
    have h : (∫ _ : A, (1 : ℝ) ∂μ) ≤ W := integral_mono (integrable_const _) hi hT
    simpa using lt_of_lt_of_le (by simp : (0 : ℝ) < ∫ _ : A, (1 : ℝ) ∂μ) h
  have hg : Integrable G μ :=
    budget_integrable_ite hz.integrable_sq (measurableSet_lt measurable_const ht)
  have hz' := hz.integrable (by norm_num)
  have hy : Integrable Y μ := budget_integrable_ite hz' (measurableSet_le ht measurable_const)
  have hp (x : A) : 2 * r * (Y x - Z x) ≤ G x + (r ^ 2 / N) * T x := by
    have hx : 0 ≤ T x := le_trans zero_le_one (hT x)
    have hgx : 0 ≤ G x := by unfold G; split <;> positivity
    by_cases h : T x ≤ N
    · simp only [Y, h, ite_true, sub_self, mul_zero]
      exact add_nonneg hgx (by positivity)
    · have h' := lt_of_not_ge h
      rw [show Y x = 0 by simp [Y, h], show G x = Z x ^ 2 by simp [G, hle.trans_lt h']]
      have hu := mul_le_mul_of_nonneg_left h'.le (by positivity : 0 ≤ r ^ 2 / N)
      rw [div_mul_cancel₀ _ hN.ne'] at hu
      nlinarith [sq_nonneg (Z x + r)]
  have h := integral_mono ((hy.sub hz').const_mul (2 * r))
    (hg.add (hi.const_mul (r ^ 2 / N))) hp
  change (∫ x, 2 * r * (Y x - Z x) ∂μ) ≤ ∫ x, G x + (r ^ 2 / N) * T x ∂μ at h
  rw [integral_const_mul, integral_sub hy hz', integral_add hg (hi.const_mul _),
    integral_const_mul] at h
  change 2 * r * m ≤ (∫ x, G x ∂μ) + (r ^ 2 / N) * W at h
  have he : 2 * r * m - (r ^ 2 / N) * W = N * m ^ 2 / W := by
    unfold r
    field_simp
    ring
  change N * m ^ 2 ≤ W * ∫ x, G x ∂μ
  rw [mul_comm W, ← div_le_iff₀ hw, ← he]
  linarith

private theorem budget_tail_probability {T C : A → ℝ} {t : ℝ}
    (hT : ∀ x, 1 ≤ T x) (ht : Measurable T) (hi : Integrable T μ)
    (hc : Measurable C) (hct : ∀ x, C x ≤ T x) :
    let p := μ.real {x | t < C x}
    let B := ∫ x, (if t < T x then T x else 0) ∂μ
    p ≤ B ∧ t * p ≤ B := by
  intro p B
  let I := {x | t < C x}.indicator (fun _ => (1 : ℝ))
  have hs : MeasurableSet {x | t < C x} := measurableSet_lt measurable_const hc
  have hf : Integrable I μ := (integrable_const _).indicator hs
  have he : p = ∫ x, I x ∂μ := (integral_indicator_one hs).symm
  have hg := budget_integrable_ite hi (measurableSet_lt (measurable_const (a := t)) ht)
  rw [he, ← integral_const_mul]
  constructor
  · refine integral_mono hf hg (fun x => ?_)
    by_cases h : t < C x
    · simp [I, h, h.trans_le (hct x), hT x]
    · simp [I, h]
      split <;> linarith [hT x]
  · refine integral_mono (hf.const_mul t) hg (fun x => ?_)
    by_cases h : t < C x
    · have hh := h.trans_le (hct x)
      simp [I, h, hh, hh.le]
    · simp [I, h]
      split <;> linarith [hT x]

private theorem budget_tail_score {T C Z Y : A → ℝ} {t : ℝ}
    (ht : Measurable T) (hc : Measurable C) (hct : ∀ x, C x ≤ T x)
    (hz : MemLp Z 2 μ) (hy : MemLp Y 2 μ) (hyz : ∀ x, Y x ^ 2 ≤ Z x ^ 2) :
    let V := ∫ x, Z x ^ 2 ∂μ
    let m := ∫ x, Y x ∂μ
    let p := μ.real {x | t < C x}
    let S := ∫ x, (if t < T x then Z x ^ 2 else 0) ∂μ
    variance Y μ ≤ V ∧
      (∫ x, (if t < C x then (Y x - m) ^ 2 else 0) ∂μ) ≤ 2 * S + 2 * V * p := by
  intro V m p S
  have hv : variance Y μ = (∫ x, Y x ^ 2 ∂μ) - m ^ 2 := variance_eq_sub hy
  have hv' : (∫ x, Y x ^ 2 ∂μ) ≤ V := integral_mono hy.integrable_sq hz.integrable_sq hyz
  refine ⟨by linarith [sq_nonneg m], ?_⟩
  let I := {x | t < C x}.indicator (fun _ => (1 : ℝ))
  let F := fun x => if t < T x then Z x ^ 2 else 0
  have hs : MeasurableSet {x | t < C x} := measurableSet_lt measurable_const hc
  have hi : Integrable I μ := (integrable_const _).indicator hs
  have hf : Integrable F μ := budget_integrable_ite hz.integrable_sq (measurableSet_lt measurable_const ht)
  have he : 2 * S + 2 * V * p = ∫ x, 2 * F x + 2 * V * I x ∂μ := by
    rw [integral_add (hf.const_mul 2) (hi.const_mul _), integral_const_mul, integral_const_mul,
      show (∫ x, I x ∂μ) = p from integral_indicator_one hs]
  have hm : m ^ 2 ≤ V := by linarith [variance_nonneg Y μ]
  have hy' : MemLp (fun x => Y x - m) 2 μ := hy.sub (memLp_const _)
  rw [he]
  refine integral_mono (budget_integrable_ite hy'.integrable_sq hs)
    ((hf.const_mul 2).add (hi.const_mul _)) (fun x => ?_)
  change (if t < C x then (Y x - m) ^ 2 else 0) ≤ 2 * F x + 2 * V * I x
  by_cases h : t < C x
  · simp only [h, ite_true, F, h.trans_le (hct x), I, Set.indicator, Set.mem_ofPred_eq, mul_one]
    nlinarith [hyz x, sq_nonneg (Y x + m)]
  · simp [h, I, F]
    split <;> positivity

private theorem budget_truncation_combine {c W v V p S B A b N d η : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ W) (hv : 0 ≤ v) (hv' : v ≤ V)
    (hp : 0 ≤ p) (hp' : p ≤ B) (hpb : η * b * p ≤ B)
    (hS : 0 ≤ S) (hA : A ≤ 2 * S + 2 * V * p)
    (hη : 0 < η) (hη' : η < 1 / 8) (hb : 0 ≤ b)
    (hN : b ≤ 8 * N) (hN' : 4 * N ≤ b) (hd : N * d ^ 2 ≤ W * S) :
    v * c / (1 - 2 * η) + 2 * c * A + 2 * p * v * (b + N) + b * d ^ 2 ≤
      V * W / (1 - 2 * η) + 12 * W * S + (4 * W + 3 / η) * V * B := by
  have hw := hc.trans hc'
  have hu := hv.trans hv'
  have h1 := div_le_div_of_nonneg_right (mul_le_mul hv' hc' hc hu)
    (by linarith : 0 ≤ 1 - 2 * η)
  have h2 : 2 * c * A ≤ 2 * W * (2 * S + 2 * V * B) := by
    refine le_trans (mul_le_mul_of_nonneg_left hA (by positivity)) ?_
    exact mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
  have h3 : 2 * p * v * (b + N) ≤ 3 / η * V * B := by
    calc
      _ = (2 * (b + N)) * (p * v) := by ring
      _ ≤ (3 * b) * (p * V) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left hv' hp) (by positivity) (by positivity)
      _ = 3 / η * V * (η * b * p) := by field_simp
      _ ≤ 3 / η * V * B := by gcongr
  have h4 : b * d ^ 2 ≤ 8 * (W * S) := by
    linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg d), hd]
  linarith only [h1, h2, h3, h4]

/-- Hard-budget truncation, nonasymptotic form. The remainder depends
only on the two integrable tails and the first two even moments. -/
theorem budget_truncated_mse {T Z : A → ℝ} {η θ : ℝ} {b : ℕ}
    (hT : ∀ x, 1 ≤ T x) (ht : Measurable T) (hi : Integrable T μ)
    (hZ : Measurable Z) (hz : MemLp Z 2 μ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hunb : (∫ x, Z x ∂μ) + 1/2 = θ) (hb : 4 ≤ b) (hη : 0 < η) (hη' : η < 1/8) :
    let N := ((b / 4 : ℕ) : ℝ)
    let K := completedCount (fun x => min (T x) N) b
    let avg := fun ω => (∑ i ∈ range (K ω), if T (ω i) ≤ N then Z (ω i) else 0) / (K ω : ℝ)
    let V := ∫ x, Z x ^ 2 ∂μ
    let W := ∫ x, T x ∂μ
    let S := ∫ x, (if η * b < T x then Z x ^ 2 else 0) ∂μ
    let B := ∫ x, (if η * b < T x then T x else 0) ∂μ
    b * (∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ) ^ 2 ∂𝓟) ≤
      V * W / (1 - 2 * η) + 12 * W * S + (4 * W + 3 / η) * V * B := by
  intro N K avg V W S B
  have hn : 1 ≤ N := by unfold N; exact_mod_cast (show 1 ≤ b / 4 by omega)
  have hn' : 4 * N ≤ b := by unfold N; exact_mod_cast (show 4 * (b / 4) ≤ b by omega)
  have hn'' : (b : ℝ) ≤ 8 * N := by unfold N; exact_mod_cast (show b ≤ 8 * (b / 4) by omega)
  have htN : η * b ≤ N := by
    linarith [mul_le_mul_of_nonneg_right hη'.le (Nat.cast_nonneg (α := ℝ) b)]
  let C := fun x => min (T x) N
  let Y := fun x => if T x ≤ N then Z x else 0
  have hm : Measurable C := ht.min measurable_const
  have hc (x) : 1 ≤ C x := le_min (hT x) hn
  have hcn (x) : C x ≤ N := min_le_right _ _
  have hct (x) : C x ≤ T x := min_le_left _ _
  have hci : Integrable C μ :=
    .of_mem_Icc 1 N hm.aemeasurable (ae_of_all _ (fun x => ⟨hc x, hcn x⟩))
  have hc0 : 0 ≤ ∫ x, C x ∂μ := integral_nonneg (fun x => zero_le_one.trans (hc x))
  have hcw : (∫ x, C x ∂μ) ≤ W := integral_mono hci hi hct
  have hset : MeasurableSet {x | T x ≤ N} := measurableSet_le ht measurable_const
  have hy : Measurable Y := Measurable.ite hset hZ measurable_const
  have hyz (x) : Y x ^ 2 ≤ Z x ^ 2 := by
    unfold Y
    split
    · exact le_rfl
    · simpa using sq_nonneg (Z x)
  have hy' : MemLp Y 2 μ := by
    refine (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr
      (hz.integrable_sq.mono' (hy.aestronglyMeasurable.pow 2) (ae_of_all _ fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hyz x
  have hv := budget_tail_score (t := η * b) ht hm hct hz hy' hyz
  have hp := budget_tail_probability (t := η * b) hT ht hi hm hct
  have hS : 0 ≤ S := integral_nonneg (fun _ => by split <;> positivity)
  have hd := budget_truncation_bias hT ht hi hz (by linarith : 0 < N) htN
  have h := completed_clipped_mse hc hcn hn' (by linarith : η < 1 / 4) hm hy hy' hθ
  have he : (∫ x, Y x ∂μ) + 1/2 - θ = (∫ x, Y x ∂μ) - (∫ x, Z x ∂μ) := by linarith
  dsimp only at h
  rw [he] at h
  exact h.trans (budget_truncation_combine hc0 hcw (variance_nonneg Y μ) hv.1
    measureReal_nonneg hp.1 hp.2 hS hv.2 hη hη' (by positivity) hn'' hn' hd)

end ThresholdHC.SharpConstants
end

/-!
# Changing the cost and score with the budget

A triangular-array transfer for §7. Both remainders in the completed
average bound are controlled by second cost and fourth score moments.
No independence of the cost and score of a given call is required.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

private theorem budget_fourth_control {z m c t : ℝ} (ht : t < c) :
    t * (z - m) ^ 2 ≤ 8 * z ^ 4 + 8 * m ^ 4 + c ^ 2 := by
  have hh : (z - m) ^ 2 ≤ 2 * (z ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (z + m)]
  have he := mul_self_le_mul_self (sq_nonneg _) hh
  nlinarith [sq_nonneg (z ^ 2 - m ^ 2), sq_nonneg ((z - m) ^ 2 - c),
    sq_nonneg ((z - m) ^ 2), sq_nonneg c, mul_le_mul_of_nonneg_right ht.le (sq_nonneg (z - m))]

private theorem budget_fourth_tail {C Z : A → ℝ} {t : ℝ}
    (ht : 0 < t) (hm : Measurable C) (hc : Integrable (fun x => C x ^ 2) μ)
    (hz : MemLp Z 2 μ) (hz4 : Integrable (fun x => Z x ^ 4) μ) :
    let m := ∫ x, Z x ∂μ
    let V := ∫ x, Z x ^ 4 ∂μ
    let W := ∫ x, C x ^ 2 ∂μ
    t * (∫ x, (if t < C x then (Z x - m) ^ 2 else 0) ∂μ) ≤ 16 * V + W ∧
      t ^ 2 * μ.real {x | t < C x} ≤ W := by
  intro m V W
  have hs : MeasurableSet {x | t < C x} := measurableSet_lt measurable_const hm
  have he : m ^ 2 ≤ (∫ x, Z x ^ 2 ∂μ) := by
    have h : 0 ≤ (∫ x, Z x ^ 2 ∂μ) - m ^ 2 := (variance_eq_sub hz) ▸ variance_nonneg Z μ
    linarith
  have hz2 : MemLp (fun x => Z x ^ 2) 2 μ := by
    have hZ : AEStronglyMeasurable (fun x => Z x ^ 2) μ := hz.aestronglyMeasurable.pow 2
    rw [memLp_two_iff_integrable_sq hZ]
    simpa only [← pow_mul, show 2 * 2 = 4 from rfl] using hz4
  have he' : (∫ x, Z x ^ 2 ∂μ) ^ 2 ≤ V := by
    have h := variance_nonneg (fun x => Z x ^ 2) μ
    rw [variance_eq_sub hz2] at h
    change 0 ≤ (∫ x, (Z x ^ 2) ^ 2 ∂μ) - _ at h
    simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h
    exact sub_nonneg.mp h
  have he4 : m ^ 4 ≤ V := by nlinarith only [mul_self_le_mul_self (sq_nonneg m) he, he']
  constructor
  · have hy : MemLp (fun x => Z x - m) 2 μ := hz.sub (memLp_const m)
    have h1 := hz4.const_mul (8 : ℝ)
    have h2 : Integrable (fun _ : A => 8 * m ^ 4) μ := integrable_const _
    have h12 : Integrable (fun x => 8 * Z x ^ 4 + 8 * m ^ 4) μ := h1.add h2
    rw [← integral_const_mul]
    refine le_trans (integral_mono ((budget_integrable_ite hy.integrable_sq hs).const_mul t)
      (h12.add hc) ?_) ?_
    · intro x
      change t * (if t < C x then (Z x - m) ^ 2 else 0) ≤ 8 * Z x ^ 4 + 8 * m ^ 4 + C x ^ 2
      split
      · exact budget_fourth_control (by assumption)
      · rw [mul_zero]
        positivity
    · change (∫ x, 8 * Z x ^ 4 + 8 * m ^ 4 + C x ^ 2 ∂μ) ≤ 16 * V + W
      rw [integral_add h12 hc, integral_add h1 h2, integral_const_mul, integral_const,
        probReal_univ, one_smul]
      change 8 * V + 8 * m ^ 4 + W ≤ 16 * V + W
      linarith
  · rw [← integral_indicator_one hs, ← integral_const_mul]
    refine integral_mono (((integrable_const (1 : ℝ)).indicator hs).const_mul _) hc ?_
    intro x
    change t ^ 2 * {x | t < C x}.indicator (fun _ => (1 : ℝ)) x ≤ C x ^ 2
    by_cases h : t < C x
    · simp [h]
      nlinarith
    · simp [h, sq_nonneg]

private theorem budget_scale_moments {b N η s c v W V p R d M : ℝ}
    (hb : 0 < b) (hN : 4 * N ≤ b) (hη : 0 < η)
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (hR : η * b * R ≤ 16 * V + W) (hP : (η * b) ^ 2 * p ≤ W)
    (hM : b * M ≤ v * c / (1 - 2 * η) + 2 * c * R + 2 * p * v * (b + N) + b * d ^ 2) :
    b * M / s ^ 2 ≤ (v / s) * (c / s) / (1 - 2 * η) +
      (2 / η) * (c / s) * (16 * (V / (b * s)) + W / (b * s)) +
      (3 / η ^ 2) * (v / s) * (W / (b * s)) + b * d ^ 2 / s ^ 2 := by
  have hr := (le_div_iff₀' (by positivity : 0 < η * b)).mpr hR
  have hp' := (le_div_iff₀' (by positivity : 0 < (η * b) ^ 2)).mpr hP
  have hu : 2 * p * v * (b + N) ≤ 3 * v * W / (η ^ 2 * b) := by
    calc
      _ = (2 * (b + N)) * (p * v) := by ring
      _ ≤ (3 * b) * (W / (η * b) ^ 2 * v) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hp' hv) (by positivity) (by positivity)
      _ = _ := by field_simp
  refine (div_le_div_of_nonneg_right (hM.trans (add_le_add_left
    (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * c)) _) hu)
      _)) (sq_nonneg s)).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Uniform transfer of the one-call asymptotics. A filter may index
both the budget and an arbitrary budget-dependent choice of sign law.
The scale s is the paper's A(r). For heat, a = α/β and d = αβ/4.
For balance, a = 2 and d = 3/8. -/
theorem budget_triangular_mse {ι : Type*} {l : Filter ι}
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (N s θ : ι → ℝ) (C Z : ι → A → ℝ)
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 4 * N i ≤ b i ∧ 0 < s i ∧
      θ i ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ x, 1 ≤ C i x) ∧ (∀ x, C i x ≤ N i) ∧
      Measurable (C i) ∧ Measurable (Z i) ∧ MemLp (Z i) 2 (P i) ∧
      Integrable (fun x => Z i x ^ 4) (P i))
    {a d : ℝ}
    (hc : Tendsto (fun i => (∫ x, C i x ∂P i) / s i) l (𝓝 a))
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hC2 : Tendsto (fun i => (∫ x, C i x ^ 2 ∂P i) / (b i * s i)) l (𝓝 0))
    (hZ4 : Tendsto (fun i => (∫ x, Z i x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0))
    (hbias : Tendsto
      (fun i => b i * ((∫ x, Z i x ∂P i) + 1/2 - θ i) ^ 2 / s i ^ 2) l (𝓝 0))
    {L : ℝ} (hL : d * a < L) :
    ∀ᶠ i in l,
      let K := completedCount (C i) (b i)
      let avg := fun ω => (∑ j ∈ range (K ω), Z i (ω j)) / (K ω : ℝ)
      b i * (∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ i) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => P i)) / s i ^ 2 < L := by
  obtain ⟨η, hη, hη4, hmain⟩ :
      ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ d * a / (1 - 2 * η) < L := by
    rcases lt_or_ge 0 L with h|h
    · obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1 / 4)
        (div_pos (sub_pos.mpr hL) (by positivity : 0 < 2 * L)))
      obtain ⟨hη4, hu⟩ := lt_min_iff.mp hη'
      refine ⟨η, hη, hη4, (div_lt_iff₀ (by linarith : 0 < 1 - 2 * η)).mpr ?_⟩
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * L)).mp hu]
    · refine ⟨1/8, by norm_num, by norm_num, ?_⟩
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 - 2 * (1 / 8))]
      linarith
  have hlim := ((((hv.mul hc).div_const (1 - 2 * η)).add
    ((hc.const_mul (2 / η)).mul ((hZ4.const_mul 16).add hC2))).add
    ((hv.const_mul (3 / η ^ 2)).mul hC2)).add hbias
  simp only [mul_zero, add_zero] at hlim
  filter_upwards [hgood, hlim.eventually (gt_mem_nhds hmain)] with i hi hbound
  obtain ⟨hb, hN, _, hθ, hC, hCN, hm, hZ, hz, hz4⟩ := hi
  have hb' : (0 : ℝ) < b i := by exact_mod_cast hb
  have hci : Integrable (fun x => C i x ^ 2) (P i) := by
    refine Integrable.of_mem_Icc 0 (N i ^ 2) (hm.pow_const 2).aemeasurable (ae_of_all _ ?_)
    intro x
    exact ⟨sq_nonneg _, by nlinarith [hC x, hCN x]⟩
  have hc0 : 0 ≤ ∫ x, C i x ∂P i := integral_nonneg (fun x => zero_le_one.trans (hC x))
  have htail := budget_fourth_tail (mul_pos hη hb') hm hci hz hz4
  have h := completed_clipped_mse hC hCN hN hη4 hm hZ hz hθ
  exact lt_of_le_of_lt (budget_scale_moments hb' hN hη hc0 (variance_nonneg _ _)
    measureReal_nonneg htail.1 htail.2 h) hbound

end ThresholdHC.SharpConstants
end

/-!
# Uniform hard-budget limit for a fixed unbiased call

The hard-budget implication in §8 is uniform over all one-call laws
sharing the reference distribution of (T,Z²). The target, and the
conditional law of the sign, may change with the budget. The existence
and optimality of the underlying unbiased call are separate questions.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem budget_tail_tendsto_zero {T F : A → ℝ} (ht : Measurable T)
    (hf : Integrable F μ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun b : ℕ => ∫ x, (if η * b < T x then F x else 0) ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun b : ℕ => η * (b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  conv_rhs => rw [← integral_zero A ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) ?_ hf.norm ?_ ?_
  · intro b
    exact (budget_integrable_ite hf (measurableSet_lt measurable_const ht)).aestronglyMeasurable
  · intro b
    exact ae_of_all _ fun x => by split <;> simp
  · refine ae_of_all _ fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (eventually_ge_atTop (T x))] with b hb
    exact (ite_eq_right (not_lt.mpr hb)).symm

omit [IsProbabilityMeasure μ] in
private theorem budget_map_transfer {ν : Measure A} {g : A → ℝ × ℝ}
    (hg : Measurable g) (h : ν.map g = μ.map g) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f (g x)) μ) :
    Integrable (fun x => f (g x)) ν ∧
    (∫ x, f (g x) ∂ν) = ∫ x, f (g x) ∂μ := by
  constructor
  · change Integrable (f ∘ g) ν
    rw [← integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable, h,
      integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable]
    exact hi
  · rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,
      ← integral_map hg.aemeasurable hf.aestronglyMeasurable, h]

omit [IsProbabilityMeasure μ] in
/-- Every constant strictly above the one-call second-moment/work product
bounds `b` times the hard-budget MSE for all sufficiently large budgets,
simultaneously for all unbiased laws with the same (T,Z²) distribution.
The threshold for "sufficiently large" is independent of the target. -/
theorem budget_truncated_uniform {T Z : A → ℝ}
    (hT : ∀ x, 1 ≤ T x) (ht : Measurable T) (hi : Integrable T μ)
    (hZ : Measurable Z) (hz : MemLp Z 2 μ)
    {L : ℝ} (hL : (∫ x, Z x ^ 2 ∂μ) * (∫ x, T x ∂μ) < L) :
    ∀ᶠ b : ℕ in atTop,
      ∀ (ν : Measure A) [IsProbabilityMeasure ν],
        ν.map (fun x => (T x, Z x ^ 2)) = μ.map (fun x => (T x, Z x ^ 2)) →
      ∀ (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → (∫ x, Z x ∂ν) + 1/2 = θ →
      let N := ((b / 4 : ℕ) : ℝ)
      let K := completedCount (fun x => min (T x) N) b
      let avg := fun ω => (∑ i ∈ range (K ω), if T (ω i) ≤ N then Z (ω i) else 0) / (K ω : ℝ)
      b * (∫ ω, (max 0 (min 1 (avg ω + 1/2)) - θ) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => ν)) < L := by
  let V := ∫ x, Z x ^ 2 ∂μ
  let W := ∫ x, T x ∂μ
  change V * W < L at hL
  have hV : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  have hW : 0 ≤ W := integral_nonneg fun x => zero_le_one.trans (hT x)
  have hL0 := lt_of_le_of_lt (mul_nonneg hV hW) hL
  obtain ⟨η, hη, hη'⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (div_pos (sub_pos.mpr hL) (by positivity : 0 < 2 * L)))
  obtain ⟨hη8, hηL⟩ := lt_min_iff.mp hη'
  have hmain : V * W / (1 - 2*η) < L := by
    rw [div_lt_iff₀ (by linarith : 0 < 1 - 2 * η)]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * L)).mp hηL]
  let S := fun b : ℕ => ∫ x, (if η * b < T x then Z x ^ 2 else 0) ∂μ
  let B := fun b : ℕ => ∫ x, (if η * b < T x then T x else 0) ∂μ
  have hs : Tendsto S atTop (𝓝 0) := budget_tail_tendsto_zero ht hz.integrable_sq hη
  have hb : Tendsto B atTop (𝓝 0) := budget_tail_tendsto_zero ht hi hη
  have hlim : Tendsto
      (fun b => V * W / (1 - 2 * η) + 12 * W * S b + (4 * W + 3 / η) * V * B b)
      atTop (𝓝 (V * W / (1 - 2 * η))) := by
    simpa only [mul_zero, add_zero] using
      (((hs.const_mul (12 * W)).const_add (V * W / (1 - 2 * η))).add
        (hb.const_mul ((4 * W + 3 / η) * V)))
  filter_upwards [eventually_ge_atTop 4, hlim.eventually (gt_mem_nhds hmain)] with b hb hbound
  intro ν hν he θ hθ hunb
  have hg : Measurable (fun x => (T x, Z x ^ 2)) := ht.prodMk (hZ.pow_const _)
  have hw := budget_map_transfer hg he measurable_fst hi
  have hv := budget_map_transfer hg he measurable_snd hz.integrable_sq
  have hz' := (memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).mpr hv.1
  have h := budget_truncated_mse hT ht hw.1 hZ hz' hθ hunb hb hη hη8
  let s := fun u : ℝ × ℝ => if η * b < u.1 then u.2 else 0
  let t := fun u : ℝ × ℝ => if η * b < u.1 then u.1 else 0
  have hm : MeasurableSet {u : ℝ × ℝ | η * b < u.1} := measurableSet_lt measurable_const measurable_fst
  have hs' : Measurable s := Measurable.ite hm measurable_snd measurable_const
  have ht' : Measurable t := Measurable.ite hm measurable_fst measurable_const
  have hM : MeasurableSet {x | η * b < T x} := measurableSet_lt measurable_const ht
  have hS : (∫ x, (if η * b < T x then Z x ^ 2 else 0) ∂ν) = S b :=
    (budget_map_transfer hg he hs' (budget_integrable_ite hz.integrable_sq hM)).2
  have hB : (∫ x, (if η * b < T x then T x else 0) ∂ν) = B b :=
    (budget_map_transfer hg he ht' (budget_integrable_ite hi hM)).2
  have hV' : (∫ x, Z x ^ 2 ∂ν) = V := hv.2
  have hW' : (∫ x, T x ∂ν) = W := hw.2
  dsimp only at h
  rw [hV', hW', hS, hB] at h
  exact lt_of_le_of_lt h hbound

end ThresholdHC.SharpConstants
end
