import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.LocallyConvex.Separation
import ThresholdHC.SharpConstants.FiniteBound
import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.TreeDual

/-! Section 8, the support function. A bounded deterministic stopping tree
of work W is started with probability 1/W. Its leaf score is an arbitrary
function of depth and head count with reference second moment at most W
before this dilution. These scores suffice to attain the support supremum
because the posterior depends only on these two statistics. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

abbrev BoundedDirection := {h : Gap → ℝ // Measurable h ∧ ∃ M : ℝ, ∀ d, |h d| ≤ M}

/-- The pairing with every bounded direction, including the start probability. -/
def treeResponse (μ : Measure Gap) (N : ℕ) (t : StopTree N × StopTree N)
    (a : ℕ → ℕ → ℝ) (h : BoundedDirection) : ℝ :=
  rootInformation (fun n k => (∫ d, wordSigned n k d * h.val d ∂μ) * a n k) N t /
    rootWork (wordProb μ) N t

def boundedResponses (μ : Measure Gap) : Set (BoundedDirection → ℝ) :=
  {r | ∃ (N : ℕ) (t : StopTree N × StopTree N) (a : ℕ → ℕ → ℝ),
    rootInformation (fun n k => wordProb μ n k * a n k ^ 2) N t ≤ rootWork (wordProb μ) N t ∧
    r = treeResponse μ N t a}

theorem rootInformation_mono {f g : ℕ → ℕ → ℝ} (h : ∀ n k, f n k ≤ g n k)
    (N : ℕ) (t : StopTree N × StopTree N) : rootInformation f N t ≤ rootInformation g N t := by
  have H (l n k : ℕ) (a : StopTree l) :
      treeInformation f l n k a ≤ treeInformation g l n k a := by
    induction l generalizing n k with
    | zero => exact h n k
    | succ l ih =>
      cases a with
      | none => exact h n k
      | some a => exact add_le_add (ih _ _ a.1) (ih _ _ a.2)
  exact add_le_add (H _ _ _ t.1) (H _ _ _ t.2)

theorem rootInformation_scale {f g : ℕ → ℕ → ℝ} {c : ℝ} (h : ∀ n k, f n k = c * g n k)
    (N : ℕ) (t : StopTree N × StopTree N) :
    rootInformation f N t = c * rootInformation g N t := by
  have H (l n k : ℕ) (a : StopTree l) :
      treeInformation f l n k a = c * treeInformation g l n k a := by
    induction l generalizing n k with
    | zero => exact h n k
    | succ l ih =>
      cases a with
      | none => exact h n k
      | some a => simp only [treeInformation, ih, mul_add]
  unfold rootInformation
  rw [H,H,mul_add]

theorem rootInformation_add (f g : ℕ → ℕ → ℝ) (N : ℕ) (t : StopTree N × StopTree N) :
    rootInformation (fun n k => f n k + g n k) N t =
    rootInformation f N t + rootInformation g N t := by
  have H (l n k : ℕ) (a : StopTree l) :
      treeInformation (fun n k => f n k + g n k) l n k a =
      treeInformation f l n k a + treeInformation g l n k a := by
    induction l generalizing n k with
    | zero => rfl
    | succ l ih =>
      cases a with
      | none => rfl
      | some a => simp only [treeInformation, ih]; ring
  unfold rootInformation
  rw [H,H]
  ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem zero_mem_boundedResponses : (0 : BoundedDirection → ℝ) ∈ boundedResponses μ := by
  refine ⟨0,((),()),fun _ _ => 0,?_,?_⟩
  · simp [rootInformation,treeInformation,rootWork,treeWork]
  · funext h
    simp [treeResponse,rootInformation,treeInformation]

theorem oneCoinJ_le_of_support (h : BoundedDirection) {b : ℝ}
    (hu : ∀ r ∈ boundedResponses μ, r h ≤ b) : oneCoinJ μ h.val ≤ b^2 := by
  obtain ⟨M,hb⟩ := h.property.2
  let : Nonempty ((N : ℕ) × (StopTree N × StopTree N)) := ⟨⟨0,(),()⟩⟩
  apply ciSup_le
  rintro ⟨N,t⟩
  let W := rootWork (wordProb μ) N t
  let V := rootInformation (wordReward μ h.val) N t
  have hw : 0 < W := rootWork_pos μ N t
  change V / W ≤ b^2
  rcases le_or_gt V 0 with hv|hv
  · exact (div_nonpos_of_nonpos_of_nonneg hv hw.le).trans (sq_nonneg _)
  let c := Real.sqrt (W/V)
  let a := fun n k => c * wordPosterior μ h.val n k
  have hs : c^2 = W/V := Real.sq_sqrt (by positivity)
  have he : c^2 * V = W := by rw [hs,div_mul_cancel₀ _ hv.ne']
  have hi : treeResponse μ N t a ∈ boundedResponses μ := by
    refine ⟨N,t,a,?_,rfl⟩
    rw [rootInformation_scale (g := wordReward μ h.val) (c := c^2)]
    · exact he.le
    · intro n k
      rw [wordReward_posterior μ hb]
      unfold a
      ring
  have hh := hu _ hi
  unfold treeResponse at hh
  rw [rootInformation_scale (g := wordReward μ h.val) (c := c)] at hh
  · change c * V / W ≤ b at hh
    have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hsq := pow_le_pow_left₀ (by positivity) hh 2
    have eq : (c*V/W)^2 = V/W := by
      rw [div_pow,mul_pow,hs]
      field_simp
    rwa [eq] at hsq
  · intro n k
    rw [wordReward_posterior μ hb, ← wordPosterior_mul μ hb]
    unfold a
    ring

theorem support_le_of_oneCoinJ (h : BoundedDirection) {b : ℝ}
    (hu : oneCoinJ μ h.val ≤ b^2) (hb : 0 ≤ b) :
    ∀ r ∈ boundedResponses μ, r h ≤ b := by
  obtain ⟨M,hM⟩ := h.property.2
  rintro _ ⟨N,t,a,ha,rfl⟩
  let W := rootWork (wordProb μ) N t
  let V := rootInformation (wordReward μ h.val) N t
  let A := rootInformation (fun n k => wordProb μ n k * a n k ^ 2) N t
  let R := rootInformation (fun n k => (∫ d, wordSigned n k d * h.val d ∂μ) * a n k) N t
  have hw : 0 < W := rootWork_pos μ N t
  have hv : V ≤ b^2*W := (div_le_iff₀ hw).mp ((oneCoinJ_ge μ hM N t).trans hu)
  have haux (c : ℝ) : 2*c*R ≤ V + c^2*A := by
    unfold R V A
    rw [← rootInformation_scale (c := 2*c) (f := fun n k =>
        2*c*((∫ d, wordSigned n k d * h.val d ∂μ) * a n k)) (fun _ _ => rfl),
      ← rootInformation_scale (c := c^2) (f := fun n k =>
        c^2*(wordProb μ n k * a n k ^ 2)) (fun _ _ => rfl),
      ← rootInformation_add]
    apply rootInformation_mono
    intro n k
    rw [wordReward_posterior μ hM, ← wordPosterior_mul μ hM]
    linarith only [mul_nonneg (wordProb_nonneg μ n k)
      (sq_nonneg (wordPosterior μ h.val n k - c*a n k))]
  change R/W ≤ b
  rw [div_le_iff₀ hw]
  by_contra! h
  have hr : 0 < R := lt_of_le_of_lt (mul_nonneg hb hw.le) h
  have h₁ := (haux (R/W)).trans (add_le_add hv
    (mul_le_mul_of_nonneg_left (show A ≤ W from ha) (sq_nonneg _)))
  field_simp at h₁
  nlinarith only [h₁, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hr
    (mul_nonneg hb hw.le))]

/-- Support function of the closed convex hull, stated using all upper bounds. -/
theorem oneCoin_support (h : BoundedDirection) {b : ℝ} (hb : 0 ≤ b) :
    (∀ r ∈ closure (convexHull ℝ (boundedResponses μ)), r h ≤ b) ↔
      oneCoinJ μ h.val ≤ b^2 := by
  constructor
  · intro hu
    exact oneCoinJ_le_of_support μ h (fun r hr =>
      hu r (subset_closure (subset_convexHull ℝ _ hr)))
  · intro hu
    have hc : Convex ℝ {r : BoundedDirection → ℝ | r h ≤ b} := by
      intro x hx y hy a b' ha hb' e
      change a * x h + b' * y h ≤ b
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb')).trans (by rw [← add_mul,e,one_mul])
    exact fun _ hr => closure_minimal
      (convexHull_min (fun r hr => support_le_of_oneCoinJ μ h hu hb r hr) hc)
      (isClosed_le (continuous_apply h) continuous_const) hr

end ThresholdHC.SharpConstants
end

/-! Section 8, separation for response pairings.
The topology here is pointwise convergence against every bounded measurable
direction. A separating functional therefore combines only finitely many
directions. This bypasses any identification of the dual of an Lp space. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter Set
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

/-- A continuous linear functional on a product of reals has finite support. -/
theorem finite_test_functional {ι : Type*} (L : StrongDual ℝ (ι → ℝ)) :
    ∃ (s : Finset ι) (c : ι → ℝ), ∀ r, L r = ∑ i ∈ s, c i * r i := by
  classical
  have H : L ⁻¹' Iio (1:ℝ) ∈ 𝓝 (0 : ι → ℝ) :=
    L.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
  rw [nhds_pi] at H
  obtain ⟨s,t,ht,hs⟩ := Filter.mem_pi'.mp H
  have hz (u : ι → ℝ) (hu : ∀ i ∈ s, u i = 0) : L u = 0 := by
    by_contra he
    have h : L ((L u)⁻¹ • u) < 1 := by
      apply hs
      intro i hi
      simp only [Pi.smul_apply,hu i hi,smul_zero]
      exact mem_of_mem_nhds (ht i)
    simp [map_smul,he,inv_mul_cancel₀] at h
  refine ⟨s, fun i => L (Pi.single i 1), fun r => ?_⟩
  have h := hz (r - ∑ i ∈ s, r i • Pi.single i (1:ℝ)) (by
    intro i hi
    simp [Finset.sum_apply,Pi.single_apply,hi])
  rw [map_sub,map_sum,sub_eq_zero] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem rootInformation_finsetSum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℕ → ℕ → ℝ) (N : ℕ) (t : StopTree N × StopTree N) :
    rootInformation (fun n k => ∑ i ∈ s, c i * f i n k) N t =
      ∑ i ∈ s, c i * rootInformation (f i) N t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rootInformation_scale (g := fun _ _ => 0) (c := 0) (fun _ _ => by simp) N t |>.trans
      (zero_mul _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [rootInformation_add, ih, rootInformation_scale (c := c i) (g := f i) (fun _ _ => rfl)]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem integrable_direction (h : BoundedDirection) : Integrable h.val μ := by
  obtain ⟨M,hM⟩ := h.property.2
  exact (integrable_const M).mono' h.property.1.aestronglyMeasurable
    (ae_of_all _ (fun d => by rw [Real.norm_eq_abs]; exact hM d))

/-- The same direction represents the functional on all tree responses
and on the constant target. -/
theorem response_functional (L : StrongDual ℝ (BoundedDirection → ℝ)) (z : ℝ) :
    ∃ h : BoundedDirection, L (fun k : BoundedDirection => z * ∫ d, k.val d ∂μ) =
      z * (∫ d, h.val d ∂μ) ∧ ∀ r ∈ boundedResponses μ, L r = r h := by
  classical
  obtain ⟨s,c,hc⟩ := finite_test_functional L
  let g (d : Gap) := ∑ k ∈ s, c k * k.val d
  have hm : Measurable g :=
    Finset.measurable_fun_sum _ (fun i _ => measurable_const.mul i.property.1)
  choose M hM using fun k : BoundedDirection => k.property.2
  have hb (d : Gap) : |g d| ≤ ∑ k ∈ s, |c k| * M k := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ d) (abs_nonneg _)
  refine ⟨⟨g,hm,_,hb⟩,?_,?_⟩
  · rw [hc]
    change (∑ k ∈ s, c k * (z * ∫ d, k.val d ∂μ)) = z * ∫ d, g d ∂μ
    unfold g
    rw [integral_finsetSum s (fun k _ => (integrable_direction μ k).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,mul_left_comm]
  rintro _ ⟨N,t,a,_,rfl⟩
  have hi (n j : ℕ) (k : BoundedDirection) :
      Integrable (fun d => wordSigned n j d * k.val d) μ := by
    apply (integrable_direction μ k).norm.mono'
    · apply AEStronglyMeasurable.mul _ (integrable_direction μ k).aestronglyMeasurable
      unfold wordSigned
      fun_prop
    · filter_upwards [] with d
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((word_bounds n j d).1.trans (word_bounds n j d).2)
  have he (n j : ℕ) :
      (∫ d, wordSigned n j d * g d ∂μ) * a n j =
        ∑ k ∈ s, c k * ((∫ d, wordSigned n j d * k.val d ∂μ) * a n j) := by
    have ht (d : Gap) : wordSigned n j d * g d =
        ∑ k ∈ s, c k * (wordSigned n j d * k.val d) := by
      unfold g
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    simp_rw [ht]
    rw [integral_finsetSum s (fun k _ => (hi n j k).const_mul _), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by rw [integral_const_mul,mul_assoc])
  rw [hc]
  simp only [treeResponse,he, rootInformation_finsetSum, Finset.sum_div, mul_div_assoc]

/-- Every finite bound on the dual gives a normalized constant response
in the closed convex hull of the diluted bounded procedures. -/
theorem constant_in_response_closure {C : ℝ} (hC : 0 < C)
    (hdual : oneCoinDual μ ≤ ENNReal.ofReal C) :
    (fun h : BoundedDirection => (2 * Real.sqrt C)⁻¹ * ∫ d, h.val d ∂μ) ∈
      closure (convexHull ℝ (boundedResponses μ)) := by
  by_contra hn
  obtain ⟨L,b,hb,hb'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (boundedResponses μ)).closure isClosed_closure hn
  obtain ⟨h,hh,hr⟩ := response_functional μ L (2*Real.sqrt C)⁻¹
  rw [hh] at hb'
  have hu (r : BoundedDirection → ℝ) (hR : r ∈ boundedResponses μ) : r h ≤ b :=
    (hr r hR).symm.le.trans (hb r (subset_closure (subset_convexHull ℝ _ hR))).le
  have hz : 0 ≤ b := hu _ (zero_mem_boundedResponses μ)
  have hj := oneCoinJ_le_of_support μ h hu
  have he : ENNReal.ofReal ((∫ d, h.val d ∂μ)^2) / (4 * ENNReal.ofReal (b^2)) ≤
      ENNReal.ofReal C := by
    apply le_trans _ hdual
    apply le_trans _ (le_iSup (fun h : BoundedDirection =>
      ENNReal.ofReal ((∫ d, h.val d ∂μ)^2) / (4 * ENNReal.ofReal (oneCoinJ μ h.val))) h)
    exact ENNReal.div_le_div le_rfl (mul_le_mul_right (ENNReal.ofReal_le_ofReal hj) _)
  rw [ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inl (by finiteness)),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  rw [lt_inv_mul_iff₀ (by positivity)] at hb'
  have hu' := pow_lt_pow_left₀ hb' (show 0 ≤ 2 * Real.sqrt C * b by positivity)
    (show (2:ℕ) ≠ 0 by norm_num)
  rw [mul_pow,mul_pow,Real.sq_sqrt hC.le] at hu'
  linarith only [he,hu']

/-- The response closure is compact in the product topology. -/
theorem compact_response_closure : IsCompact (closure (convexHull ℝ (boundedResponses μ))) := by
  let B (h : BoundedDirection) := Real.sqrt (oneCoinJ μ h.val)
  have hu (h : BoundedDirection) : ∀ r ∈ boundedResponses μ, r h ≤ B h := by
    apply support_le_of_oneCoinJ μ h _ (Real.sqrt_nonneg _)
    obtain ⟨M,hM⟩ := h.property.2
    have hj := oneCoinJ_one_flip μ hM
    rw [Real.sq_sqrt (le_trans (by positivity) hj)]
  have hneg (r : BoundedDirection → ℝ) (hr : r ∈ boundedResponses μ) : -r ∈ boundedResponses μ := by
    obtain ⟨N,t,a,ha,rfl⟩ := hr
    refine ⟨N,t,fun n k => -a n k, by simpa only [neg_sq] using ha,?_⟩
    funext h
    simp only [Pi.neg_apply,treeResponse]
    rw [rootInformation_scale (f := fun n k => (∫ d, wordSigned n k d * h.val d ∂μ) * -a n k)
      (g := fun n k => (∫ d, wordSigned n k d * h.val d ∂μ) * a n k)
      (c := -1) (fun n k => by ring)]
    ring
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -B) (b := B)) isClosed_closure ?_
  apply closure_minimal _ isClosed_Icc
  apply convexHull_min _ (convex_Icc _ _)
  intro r hr
  exact ⟨fun h => neg_le.mp (hu h _ (hneg r hr)), fun h => hu h r hr⟩

end ThresholdHC.SharpConstants
end

/-! The reference occupation and terminal measures on count states of
an ordered stopping tree. Terminal depth has mean equal to total occupation.
Flow conservation is stated weakly, allowing all test functions. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

def terminalSum (μ : Measure Gap) (N : ℕ) (t : StopTree N × StopTree N) :
    ((ℕ × ℕ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := rootInformation (fun n k => wordProb μ n k * f (n,k)) N t
  map_add' f g := by
    simp only [Pi.add_apply, mul_add]
    exact rootInformation_add _ _ N t
  map_smul' c f := by
    exact rootInformation_scale (c := c) (fun n k => show
      wordProb μ n k * (c * f (n,k)) = c * (wordProb μ n k * f (n,k)) from mul_left_comm _ _ _) N t

def branchSum (μ : Measure Gap) (N : ℕ) (t : StopTree N × StopTree N) :
    ((ℕ × ℕ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := f (0,0) + treeWork (fun n k => wordProb μ n k * f (n,k)) N 1 0 t.1 +
    treeWork (fun n k => wordProb μ n k * f (n,k)) N 1 1 t.2
  map_add' f g := by
    have H (l n k : ℕ) (a : StopTree l) :
        treeWork (fun i j => wordProb μ i j * (f+g) (i,j)) l n k a =
          treeWork (fun i j => wordProb μ i j * f (i,j)) l n k a +
          treeWork (fun i j => wordProb μ i j * g (i,j)) l n k a := by
      induction l generalizing n k with
      | zero => simp [treeWork]
      | succ l ih =>
        cases a with
        | none => simp [treeWork]
        | some a => simp only [treeWork, ih]; simp only [Pi.add_apply]; ring
    rw [H,H,Pi.add_apply]
    ring
  map_smul' c f := by
    have H (l n k : ℕ) (a : StopTree l) :
        treeWork (fun i j => wordProb μ i j * (c • f) (i,j)) l n k a =
          c * treeWork (fun i j => wordProb μ i j * f (i,j)) l n k a := by
      induction l generalizing n k with
      | zero => simp [treeWork]
      | succ l ih =>
        cases a with
        | none => simp [treeWork]
        | some a => simp only [treeWork, ih]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [H,H,Pi.smul_apply]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ] (N : ℕ) (t : StopTree N × StopTree N)

omit [IsProbabilityMeasure μ] in
theorem terminalSum_mono {f g : ℕ × ℕ → ℝ} (h : ∀ i : ℕ × ℕ, i.2 ≤ i.1 → f i ≤ g i) :
    terminalSum μ N t f ≤ terminalSum μ N t g := by
  have H (l n k : ℕ) (hk : k ≤ n) (a : StopTree l) :
      treeInformation (fun i j => wordProb μ i j * f (i,j)) l n k a ≤
      treeInformation (fun i j => wordProb μ i j * g (i,j)) l n k a := by
    induction l generalizing n k with
    | zero => exact mul_le_mul_of_nonneg_left (h _ hk) (wordProb_nonneg μ n k)
    | succ l ih =>
      cases a with
      | none => exact mul_le_mul_of_nonneg_left (h _ hk) (wordProb_nonneg μ n k)
      | some a => exact add_le_add (ih (n+1) k (by omega) a.1) (ih (n+1) (k+1) (by omega) a.2)
  exact add_le_add (H N 1 0 (by decide) t.1) (H N 1 1 le_rfl t.2)

omit [IsProbabilityMeasure μ] in
theorem branchSum_pos {f : ℕ × ℕ → ℝ} (h : 0 ≤ f) : 0 ≤ branchSum μ N t f := by
  have hw (i j : ℕ) : 0 ≤ wordProb μ i j * f (i,j) :=
    mul_nonneg (wordProb_nonneg μ i j) (h _)
  exact add_nonneg (add_nonneg (h (0,0)) (treeWork_nonneg _ hw N 1 0 t.1))
    (treeWork_nonneg _ hw N 1 1 t.2)

omit [IsProbabilityMeasure μ] in
theorem branchSum_one : branchSum μ N t 1 = rootWork (wordProb μ) N t := by
  simp [branchSum,rootWork]

/-- Every read adds one visit to its new state. This identity includes
the forced initial read and only uses the recursion of the bounded tree. -/
theorem finite_flow_identity (f g : ℕ × ℕ → ℝ) (hg : ∀ n k, k ≤ n →
    wordProb μ n k * g (n,k) = wordProb μ (n+1) k * f (n+1,k) +
      wordProb μ (n+1) (k+1) * f (n+1,k+1)) :
    terminalSum μ N t f + branchSum μ N t f = f (0,0) + branchSum μ N t g := by
  let F (i j : ℕ) := wordProb μ i j * f (i,j)
  let G (i j : ℕ) := wordProb μ i j * g (i,j)
  have H (l n k : ℕ) (hk : k ≤ n) (a : StopTree l) :
      treeInformation F l n k a + treeWork F l n k a = F n k + treeWork G l n k a := by
    induction l generalizing n k with
    | zero => rfl
    | succ l ih =>
      cases a with
      | none => rfl
      | some a =>
        change treeInformation F l (n+1) k a.1 + treeInformation F l (n+1) (k+1) a.2 +
          (F n k + treeWork F l (n+1) k a.1 + treeWork F l (n+1) (k+1) a.2) = F n k +
          (G n k + treeWork G l (n+1) k a.1 + treeWork G l (n+1) (k+1) a.2)
        have h : G n k = F (n+1) k + F (n+1) (k+1) := hg n k hk
        linarith only [h,ih (n+1) k (by omega) a.1, ih (n+1) (k+1) (by omega) a.2]
  have h : g (0,0) = F 1 0 + F 1 1 := by
    simpa [wordProb_root,F] using hg 0 0 le_rfl
  change treeInformation F N 1 0 t.1 + treeInformation F N 1 1 t.2 +
    (f (0,0) + treeWork F N 1 0 t.1 + treeWork F N 1 1 t.2) =
    f (0,0) + (g (0,0) + treeWork G N 1 0 t.1 + treeWork G N 1 1 t.2)
  linarith only [h, H N 1 0 (by omega) t.1, H N 1 1 le_rfl t.2]

theorem terminalSum_one : terminalSum μ N t 1 = 1 := by
  have H := finite_flow_identity μ N t 1 1 (by
    intro n k hk
    simp [wordProb_children μ n k hk])
  exact add_right_cancel H

theorem terminalSum_depth :
    terminalSum μ N t (fun i => (i.1:ℝ)) = rootWork (wordProb μ) N t := by
  let f (i : ℕ × ℕ) := (i.1:ℝ)
  have H := finite_flow_identity μ N t f (f+1) (by
    intro n k hk
    simp only [Pi.add_apply,Pi.one_apply,f,Nat.cast_add,Nat.cast_one]
    rw [← add_mul, wordProb_children μ n k hk])
  rw [map_add, branchSum_one] at H
  change terminalSum μ N t f = _
  have hz : f (0,0) = 0 := by simp [f]
  linarith only [H,hz]

omit [IsProbabilityMeasure μ] in
theorem terminalSum_cauchy (a v : ℕ × ℕ → ℝ)
    (ha : terminalSum μ N t (a*a) ≤ rootWork (wordProb μ) N t)
    (hw : 0 < rootWork (wordProb μ) N t) :
    (terminalSum μ N t (a*v))^2 ≤ rootWork (wordProb μ) N t * terminalSum μ N t (v*v) := by
  let W := rootWork (wordProb μ) N t
  let L := terminalSum μ N t
  let c := L (a*v) / W
  have H : L ((2*c) • (a*v)) ≤ L (c^2 • (a*a) + v*v) := by
    apply terminalSum_mono
    intro i _
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith only [sq_nonneg (c * a i - v i)]
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at H
  have h := H.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (show L (a*a) ≤ W from ha) (sq_nonneg _)) _)
  have hW : 0 < W := hw
  change (L (a*v))^2 ≤ W * L (v*v)
  unfold c at h
  field_simp at h
  linarith only [h]

end ThresholdHC.SharpConstants
end

/-! Compact lifts for normalized responses. The additional coordinates are
the probability of starting, terminal mass, continuation mass and signed
terminal score mass at each depth and head count, all under the reference law.
The tests for the terminal distribution and flow are finite sums. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

abbrev LeafSpace := (BoundedDirection → ℝ) × ℝ × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)

/-- The reference statistics of a finite tree started with probability 1/W. -/
def leafData (μ : Measure Gap) (N : ℕ) (t : StopTree N × StopTree N)
    (a : ℕ → ℕ → ℝ) : LeafSpace :=
  let W := rootWork (wordProb μ) N t
  (treeResponse μ N t a, 1 / W,
   fun i => terminalSum μ N t (Pi.single i 1) / W,
   fun i => branchSum μ N t (Pi.single i 1) / W,
   fun i => terminalSum μ N t ((fun j => a j.1 j.2) * Pi.single i 1) / W)

def leafSet (μ : Measure Gap) : Set LeafSpace :=
  {x | ∃ (N : ℕ) (t : StopTree N × StopTree N) (a : ℕ → ℕ → ℝ),
    rootInformation (fun n k => wordProb μ n k * a n k ^ 2) N t ≤ rootWork (wordProb μ) N t ∧
    x = leafData μ N t a}

/-- Finite pairing, with the test automatically restricted to the indicated set. -/
def leafPair (s : Finset (ℕ × ℕ)) (v m : ℕ × ℕ → ℝ) : ℝ := ∑ i ∈ s, v i * m i

theorem leafPair_mix (s : Finset (ℕ × ℕ)) (v x y : ℕ × ℕ → ℝ) (a b : ℝ) :
    leafPair s v (a • x + b • y) = a * leafPair s v x + b * leafPair s v y := by
  unfold leafPair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)

@[fun_prop]
theorem continuous_leafPair {X : Type*} [TopologicalSpace X] (s : Finset (ℕ × ℕ))
    (v : ℕ × ℕ → ℝ) {m : X → ℕ × ℕ → ℝ} (hm : Continuous m) :
    Continuous (fun x => leafPair s v (m x)) := by
  unfold leafPair
  fun_prop

theorem leafPair_linear (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ)
    (L : ((ℕ × ℕ) → ℝ) →ₗ[ℝ] ℝ) (W : ℝ) :
    leafPair s v (fun i => L (Pi.single i 1) / W) =
      L (fun i => if i ∈ s then v i else 0) / W := by
  have he : (fun i => if i ∈ s then v i else 0) =
      ∑ i ∈ s, v i • Pi.single i (1:ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,Finset.sum_div]
  simp only [leafPair,map_smul,smul_eq_mul,mul_div_assoc]

theorem leafPair_score (s : Finset (ℕ × ℕ)) (v a : ℕ × ℕ → ℝ)
    (L : ((ℕ × ℕ) → ℝ) →ₗ[ℝ] ℝ) (W : ℝ) :
    leafPair s v (fun i => L (a * Pi.single i 1) / W) =
      L (a * (fun i => if i ∈ s then v i else 0)) / W := by
  let T : ((ℕ × ℕ) → ℝ) →ₗ[ℝ] ℝ := L.comp (LinearMap.mul ℝ _ a)
  exact leafPair_linear s v T W

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem leafData_bounds (x : LeafSpace) (hx : x ∈ leafSet μ) :
    x.2 ∈ Icc (0,0,0,-1) (1,1,1,1) := by
  obtain ⟨N,t,a,ha,rfl⟩ := hx
  let W := rootWork (wordProb μ) N t
  have hw : 1 ≤ W := (rootWork_bounds _ (wordProb_nonneg μ)
    (wordProb_children μ) (wordProb_root μ) N t).1
  have hp : 0 < W := zero_lt_one.trans_le hw
  have he (i j : ℕ × ℕ) : (Pi.single i (1:ℝ) : ℕ × ℕ → ℝ) j ∈ Icc (0:ℝ) 1 := by
    by_cases hj : j = i <;> simp [hj]
  have h₁ (i : ℕ × ℕ) : terminalSum μ N t (Pi.single i 1) / W ∈ Icc (0:ℝ) 1 := by
    have H := terminalSum_mono μ N t (f := 0) (g := Pi.single i 1) (fun j _ => (he i j).1)
    have K := terminalSum_mono μ N t (f := Pi.single i 1) (g := 1) (fun j _ => (he i j).2)
    rw [map_zero] at H
    rw [terminalSum_one] at K
    exact ⟨div_nonneg H hp.le, (div_le_one hp).mpr (K.trans hw)⟩
  have h₂ (i : ℕ × ℕ) : branchSum μ N t (Pi.single i 1) / W ∈ Icc (0:ℝ) 1 := by
    have H := branchSum_pos μ N t (f := 1 - Pi.single i 1)
      (sub_nonneg.mpr (fun j => (he i j).2))
    rw [map_sub,branchSum_one] at H
    exact ⟨div_nonneg (branchSum_pos μ N t (fun j => (he i j).1)) hp.le,
      (div_le_one hp).mpr (sub_nonneg.mp H)⟩
  let A (i : ℕ × ℕ) := a i.1 i.2
  have h₃ (i : ℕ × ℕ) :
      |terminalSum μ N t (A * Pi.single i 1) / W| ≤ 1 := by
    have hA : terminalSum μ N t (A*A) ≤ W := by
      simpa only [terminalSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,A,sq] using ha
    have H := terminalSum_cauchy μ N t A (Pi.single i 1) hA hp
    have K := terminalSum_mono μ N t (f := Pi.single i 1 * Pi.single i 1) (g := 1) (by
      intro j _
      change (Pi.single i (1:ℝ) : ℕ × ℕ → ℝ) j * (Pi.single i (1:ℝ) : ℕ × ℕ → ℝ) j ≤ 1
      by_cases hj : j = i <;> simp [hj])
    rw [terminalSum_one] at K
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact (sq_le_sq.mp (H.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (K.trans hw) hp.le))).trans
      (abs_of_pos hp).le
  exact ⟨⟨by exact div_nonneg zero_le_one hp.le,fun i => (h₁ i).1,fun i => (h₂ i).1,
      fun i => (abs_le.mp (h₃ i)).1⟩,
    ⟨(div_le_one hp).mpr hw,fun i => (h₁ i).2,fun i => (h₂ i).2,fun i => (abs_le.mp (h₃ i)).2⟩⟩

theorem leaf_closure_lift {r : BoundedDirection → ℝ}
    (hr : r ∈ closure (convexHull ℝ (boundedResponses μ))) :
    ∃ x ∈ closure (convexHull ℝ (leafSet μ)), x.1 = r := by
  let K := closure (convexHull ℝ (boundedResponses μ))
  let I : Set (ℝ × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)) :=
    Icc (0,0,0,-1) (1,1,1,1)
  have hc : IsCompact (closure (convexHull ℝ (leafSet μ))) := by
    refine IsCompact.of_isClosed_subset ((compact_response_closure μ).prod
      (show IsCompact I from isCompact_Icc)) isClosed_closure ?_
    apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
    apply convexHull_min _ (((convex_convexHull ℝ _).closure).prod (convex_Icc _ _))
    intro x hx
    refine ⟨subset_closure (subset_convexHull ℝ _ ?_),leafData_bounds μ x hx⟩
    obtain ⟨N,t,a,ha,rfl⟩ := hx
    exact ⟨N,t,a,ha,rfl⟩
  have hconv : Convex ℝ (Prod.fst '' (closure (convexHull ℝ (leafSet μ)))) :=
    (convex_convexHull ℝ (leafSet μ)).closure.linear_image (LinearMap.fst ℝ _ _)
  apply (show closure (convexHull ℝ (boundedResponses μ)) ⊆
    Prod.fst '' (closure (convexHull ℝ (leafSet μ))) from ?_) hr
  apply closure_minimal _ (hc.image continuous_fst).isClosed
  apply convexHull_min _ hconv
  rintro _ ⟨N,t,a,ha,rfl⟩
  exact ⟨leafData μ N t a,subset_closure (subset_convexHull ℝ _ ⟨N,t,a,ha,rfl⟩),rfl⟩

end ThresholdHC.SharpConstants
end

/-! A normalized one-coin rule described by its terminal and continuation
masses. No finite-support assumption on the gap law is used. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem leaf_limit_le (F : LeafSpace → ℝ) (b : ℝ) (hF : Continuous F)
    (hl : ∀ (x y : LeafSpace) (u v : ℝ), F (u • x + v • y) = u*F x + v*F y)
    (H : ∀ x ∈ leafSet μ, F x ≤ b) {x : LeafSpace}
    (hx : x ∈ closure (convexHull ℝ (leafSet μ))) : F x ≤ b := by
  have hc : Convex ℝ {x | F x ≤ b} := by
    intro x h y k u v hu hv he
    change F _ ≤ b
    rw [hl]
    exact (add_le_add (mul_le_mul_of_nonneg_left h hu)
      (mul_le_mul_of_nonneg_left k hv)).trans (by rw [← add_mul,he,one_mul])
  exact closure_minimal (convexHull_min (fun y hy => H y hy) hc) (isClosed_le hF continuous_const) hx

omit [IsProbabilityMeasure μ] in
theorem leaf_limit_eq (F : LeafSpace → ℝ) (hF : Continuous F)
    (hl : ∀ (x y : LeafSpace) (u v : ℝ), F (u • x + v • y) = u*F x + v*F y)
    (H : ∀ x ∈ leafSet μ, F x = 0) {x : LeafSpace}
    (hx : x ∈ closure (convexHull ℝ (leafSet μ))) : F x = 0 := by
  have hc : Convex ℝ {x | F x = 0} := by
    intro x h y k u v _ _ _
    change F _ = 0
    rw [hl,show F x = 0 from h,show F y = 0 from k]
    ring
  exact closure_minimal (convexHull_min (fun y hy => H y hy) hc) (isClosed_eq hF continuous_const) hx

theorem leaf_limit_flow {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) (f g : ℕ × ℕ → ℝ)
    (hf : ∀ i, i ∉ s → f i = 0) (hg : ∀ i, i ∉ s → g i = 0)
    (he : ∀ n k, k ≤ n → wordProb μ n k * g (n,k) = wordProb μ (n+1) k * f (n+1,k) +
      wordProb μ (n+1) (k+1) * f (n+1,k+1)) :
    leafPair s f x.2.2.1 + leafPair s f x.2.2.2.1 =
      f (0,0) * x.2.1 + leafPair s g x.2.2.2.1 := by
  rw [← sub_eq_zero]
  apply leaf_limit_eq μ (fun y => leafPair s f y.2.2.1 + leafPair s f y.2.2.2.1 -
    (f (0,0) * y.2.1 + leafPair s g y.2.2.2.1)) (by fun_prop) _ _ hx
  · intro y z u v
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix,smul_eq_mul]
    ring
  · rintro _ ⟨N,t,a,_,rfl⟩
    have H (v : ℕ × ℕ → ℝ) (hv : ∀ i, i ∉ s → v i = 0) :
        (fun i => if i ∈ s then v i else 0) = v := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi, hv]
    simp only [leafData,leafPair_linear,H f hf,H g hg]
    rw [← add_div,finite_flow_identity μ N t f g he]
    ring

theorem leaf_limit_moment {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ) :
    2 * leafPair s v x.2.2.2.2 - leafPair s (v*v) x.2.2.1 ≤ 1 := by
  apply leaf_limit_le μ (fun y => 2 * leafPair s v y.2.2.2.2 - leafPair s (v*v) y.2.2.1)
    1 (by fun_prop) _ _ hx
  · intro y z u w
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix]
    ring
  · rintro _ ⟨N,t,a,ha,rfl⟩
    simp only [leafData,leafPair_score,leafPair_linear]
    let A (i : ℕ × ℕ) := a i.1 i.2
    have hA : terminalSum μ N t (A*A) ≤ rootWork (wordProb μ) N t := by
      simpa only [terminalSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,A,sq] using ha
    rw [← mul_div_assoc,← sub_div,div_le_one (rootWork_pos μ N t)]
    apply le_trans _ hA
    rw [← smul_eq_mul,← map_smul,← map_sub]
    apply terminalSum_mono
    intro i _
    by_cases hi : i ∈ s
    · simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,ite_eq_left hi,smul_eq_mul,A]
      nlinarith only [sq_nonneg (a i.1 i.2 - v i)]
    · simp [hi,mul_self_nonneg]

theorem leaf_limit_work {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) : leafPair s (fun i => (i.1:ℝ)) x.2.2.1 ≤ 1 := by
  apply leaf_limit_le μ (fun y => leafPair s (fun i => (i.1:ℝ)) y.2.2.1) 1 (by fun_prop) _ _ hx
  · intro y z u w
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix]
  · rintro _ ⟨N,t,a,_,rfl⟩
    simp only [leafData,leafPair_linear]
    rw [div_le_one (rootWork_pos μ N t),← terminalSum_depth μ N t]
    apply terminalSum_mono
    intro i _
    split <;> simp

theorem leaf_limit_box {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ))) :
    x.2 ∈ Icc (0,0,0,-1) (1,1,1,1) := by
  have H : closure (convexHull ℝ (leafSet μ)) ⊆
      (univ : Set (BoundedDirection → ℝ)) ×ˢ Icc (0,0,0,-1) (1,1,1,1) := by
    refine closure_minimal (convexHull_min ?_ ((convex_univ).prod (convex_Icc _ _)))
      (isClosed_univ.prod isClosed_Icc)
    exact fun y hy => ⟨mem_univ _,leafData_bounds μ y hy⟩
  exact (H hx).2

theorem leaf_limit_mass {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) : leafPair s 1 x.2.2.1 ≤ x.2.1 := by
  rw [← sub_nonpos]
  apply leaf_limit_le μ (fun y => leafPair s 1 y.2.2.1 - y.2.1) 0 (by fun_prop) _ _ hx
  · intro y z u v
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix,smul_eq_mul]
    ring
  · rintro _ ⟨N,t,a,_,rfl⟩
    simp only [leafData,leafPair_linear,sub_nonpos]
    apply div_le_div_of_nonneg_right _ (rootWork_pos μ N t).le
    rw [← terminalSum_one μ N t]
    apply terminalSum_mono
    intro i _
    split <;> simp

/-- Uniform tightness of the stopped mass. -/
theorem leaf_limit_tight {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) (K : ℕ) (hs : ∀ i : ℕ × ℕ, i.2 ≤ i.1 → i.1 < K → i ∈ s) :
    (K:ℝ) * (x.2.1 - leafPair s 1 x.2.2.1) ≤ 1 := by
  apply leaf_limit_le μ (fun y => (K:ℝ) * (y.2.1 - leafPair s 1 y.2.2.1)) 1 (by fun_prop) _ _ hx
  · intro y z u v
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix,smul_eq_mul]
    ring
  · rintro _ ⟨N,t,a,_,rfl⟩
    simp only [leafData,leafPair_linear]
    rw [← sub_div,← mul_div_assoc,div_le_one (rootWork_pos μ N t),
      ← terminalSum_depth μ N t,← terminalSum_one μ N t,← map_sub,← smul_eq_mul,← map_smul]
    apply terminalSum_mono
    intro i hi
    by_cases h : i ∈ s
    · simp [h]
    · have hK : K ≤ i.1 := le_of_not_gt (fun hl => h (hs i hi hl))
      simp [h,hK]

/-- The polar moment inequality forces the score mass to vanish on a null stop. -/
theorem leaf_limit_factor {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (i : ℕ × ℕ) : x.2.2.2.2 i = x.2.2.1 i * (x.2.2.2.2 i / x.2.2.1 i) := by
  by_cases h : x.2.2.1 i = 0
  · have H := leaf_limit_moment μ hx {i} (fun _ => (x.2.2.2.2 i)⁻¹)
    by_cases hz : x.2.2.2.2 i = 0
    · simp [hz]
    · simp [leafPair,h,inv_mul_cancel₀ hz] at H
  · exact (mul_div_cancel₀ _ h).symm

theorem leaf_limit_score_moment {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) :
    leafPair s (fun i => (x.2.2.2.2 i / x.2.2.1 i)^2) x.2.2.1 ≤ 1 := by
  let v (i : ℕ × ℕ) := x.2.2.2.2 i / x.2.2.1 i
  have he : leafPair s v x.2.2.2.2 = leafPair s (v*v) x.2.2.1 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.mul_apply,leaf_limit_factor μ hx i]
    change v i * (x.2.2.1 i * v i) = v i * v i * x.2.2.1 i
    ring
  have H := leaf_limit_moment μ hx s v
  rw [he] at H
  have h : (fun i => (x.2.2.2.2 i / x.2.2.1 i)^2) = v*v := by
    funext; simp [v,sq]
  rw [h]
  linarith only [H]

end ThresholdHC.SharpConstants
end

/-! Continuity of the stopped score pairing. The error bound holds for every
finite superset of the states below depth K. Consequently the pairing is a
genuine unordered, absolutely summable series, including at a limit flow. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem leaf_limit_pair_bound {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (s : Finset (ℕ × ℕ)) (K : ℕ) (hs : ∀ i : ℕ × ℕ, i.2 ≤ i.1 → i.1 < K → i ∈ s)
    (h : BoundedDirection) {H : ℝ} (hb : ∀ d, |h.val d| ≤ H) :
    (K:ℝ) * (x.1 h - leafPair s (fun i => wordPosterior μ h.val i.1 i.2) x.2.2.2.2)^2 ≤ H^2 := by
  let G (i : ℕ × ℕ) := wordPosterior μ h.val i.1 i.2
  let R (y : LeafSpace) := y.1 h - leafPair s G y.2.2.2.2
  have B (c : ℝ) : 2*c*(K:ℝ)*R x ≤ (K:ℝ) + c^2*H^2 := by
    unfold R
    apply leaf_limit_le μ (fun y => 2*c*(K:ℝ)*(y.1 h - leafPair s G y.2.2.2.2))
      _ (by fun_prop) _ _ hx
    · intro y z u v
      simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rintro _ ⟨N,t,a,ha,rfl⟩
    let A (i : ℕ × ℕ) := a i.1 i.2
    let V (i : ℕ × ℕ) := if i ∈ s then G i else 0
    let W := rootWork (wordProb μ) N t
    let L := terminalSum μ N t
    have hw : 0 < W := rootWork_pos μ N t
    have hA : L (A*A) ≤ W := by
      simpa only [L,terminalSum,LinearMap.coe_mk,AddHom.coe_mk,Pi.mul_apply,A,sq] using ha
    have he : treeResponse μ N t a h = L (A*G) / W := by
      unfold treeResponse
      change rootInformation _ _ _ / W =
        rootInformation (fun n k => wordProb μ n k * (a n k * wordPosterior μ h.val n k)) N t / W
      congr 2
      funext n k
      rw [← wordPosterior_mul μ hb]
      ring
    let D (i : ℕ × ℕ) := (i.1:ℝ)
    have hd : L D = W := terminalSum_depth μ N t
    have H₁ : L ((2*c*(K:ℝ)) • (A*G - A*V)) ≤ L ((K:ℝ) • (A*A) + (c^2*H^2) • D) := by
      apply terminalSum_mono
      intro i hi
      simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,smul_eq_mul,V,D]
      by_cases hmem : i ∈ s
      · simp only [ite_eq_left hmem,sub_self,mul_zero]
        rw [← sq]
        positivity
      rw [ite_eq_right hmem,mul_zero,sub_zero]
      have hK : (K:ℝ) ≤ i.1 := by exact_mod_cast le_of_not_gt (fun hl => hmem (hs i hi hl))
      have hG : G i ^ 2 ≤ H^2 :=
        sq_le_sq.mpr ((wordPosterior_bound μ hb _ _).trans (le_abs_self _))
      have h₂ := mul_le_mul hK hG (sq_nonneg _) (Nat.cast_nonneg _)
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg (A i - c*G i)),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg c)]
    rw [map_smul,map_sub,map_add,map_smul,map_smul,hd,smul_eq_mul,smul_eq_mul,smul_eq_mul] at H₁
    simp only [leafData,he,leafPair_score]
    change 2*c*(K:ℝ)*(L (A*G)/W - L (A*V)/W) ≤ _
    rw [← sub_div,← mul_div_assoc,div_le_iff₀ hw]
    linarith only [H₁,mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) K)]
  change (K:ℝ) * (R x)^2 ≤ _
  by_cases he : R x = 0
  · simp [he,sq_nonneg]
  have h₁ := B ((R x)⁻¹)
  have he' : 2*(R x)⁻¹*(K:ℝ)*R x = 2*K := by field_simp
  rw [he'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (R x))
  have he'' : ((R x)⁻¹ ^ 2 * H^2) * (R x)^2 = H^2 := by field_simp
  linarith only [h₂,he'']

theorem leaf_limit_pair {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (h : BoundedDirection) :
    HasSum (fun i : ℕ × ℕ => wordPosterior μ h.val i.1 i.2 * x.2.2.2.2 i) (x.1 h) := by
  obtain ⟨H,hb⟩ := h.property.2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (H^2 / ε^2)
  rw [div_lt_iff₀ (by positivity)] at hK
  filter_upwards [eventually_ge_atTop (Finset.range K ×ˢ Finset.range K)] with s hs
  have ht := leaf_limit_pair_bound μ hx s K (fun i hi h => hs (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr h,Finset.mem_range.mpr (hi.trans_lt h)⟩)) h hb
  rw [Real.dist_eq, abs_sub_comm]
  change |x.1 h - leafPair s (fun i => wordPosterior μ h.val i.1 i.2) x.2.2.2.2| < ε
  have hl := lt_of_mul_lt_mul_left (ht.trans_lt hK) (Nat.cast_nonneg K)
  exact (sq_lt_sq.mp hl).trans_eq (abs_of_pos hε)

theorem leaf_limit_total {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ))) :
    HasSum x.2.2.1 x.2.1 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / ε)
  rw [div_lt_iff₀ hε] at hK
  filter_upwards [eventually_ge_atTop (Finset.range K ×ˢ Finset.range K)] with s hs
  have ht := leaf_limit_tight μ hx s K (fun i hi h => hs (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr h,Finset.mem_range.mpr (hi.trans_lt h)⟩))
  have hu := leaf_limit_mass μ hx s
  rw [Real.dist_eq, abs_sub_comm]
  simp only [leafPair,Pi.one_apply,one_mul] at ht hu
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact lt_of_mul_lt_mul_left (ht.trans_lt hK) (Nat.cast_nonneg K)

end ThresholdHC.SharpConstants
end

/-! Recovering the stopping rule from a response in the closure. The reference
chain advances from (n,k) to (n+1,k) or (n+1,k+1) with the Bayesian
predictive probabilities. At a state with incoming mass m and stop mass a,
we stop with probability a/m. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

def predictive (μ : Measure Gap) (i j : ℕ × ℕ) : ℝ :=
  if j = (i.1+1,i.2) ∨ j = (i.1+1,i.2+1)
  then wordProb μ j.1 j.2 / wordProb μ i.1 i.2 else 0

def parentStates (j : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {(j.1-1,j.2),(j.1-1,j.2-1)}

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem predictive_identity (j : ℕ × ℕ) (n k : ℕ) (hk : k ≤ n) :
    wordProb μ n k * predictive μ (n,k) j =
      wordProb μ (n+1) k * (if (n+1,k) = j then 1 else 0) +
      wordProb μ (n+1) (k+1) * (if (n+1,k+1) = j then 1 else 0) := by
  have H (v : ℝ) (hv : 0 ≤ v) (hw : v ≤ wordProb μ n k) :
      wordProb μ n k * (v / wordProb μ n k) = v := by
    by_cases hz : wordProb μ n k = 0
    · have he := le_antisymm (hw.trans hz.le) hv
      simp [he]
    exact mul_div_cancel₀ _ hz
  have h₁ := wordProb_nonneg μ (n+1) k
  have h₂ := wordProb_nonneg μ (n+1) (k+1)
  have he := wordProb_children μ n k hk
  by_cases hj : j = (n+1,k)
  · subst j
    simpa [predictive] using H _ h₁ (by linarith)
  by_cases hj' : j = (n+1,k+1)
  · subst j
    simpa [predictive] using H _ h₂ (by linarith)
  simp [predictive,hj,hj',Ne.symm hj,Ne.symm hj']

theorem leaf_limit_balance {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (j : ℕ × ℕ) :
    x.2.2.1 j + x.2.2.2.1 j = (if j = (0,0) then x.2.1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * x.2.2.2.1 i := by
  let f (i : ℕ × ℕ) : ℝ := if i = j then 1 else 0
  let g (i : ℕ × ℕ) := predictive μ i j
  let s := insert j (parentStates j)
  have hf (i : ℕ × ℕ) (hi : i ∉ s) : f i = 0 := by
    simp [s] at hi
    simp [f, hi.1]
  have hg (i : ℕ × ℕ) (hi : i ∉ s) : g i = 0 := by
    unfold g predictive
    rw [ite_eq_right]
    intro he
    apply hi
    rcases he with he|he <;> simp [s,parentStates,he]
  have h := leaf_limit_flow μ hx s f g hf hg (predictive_identity μ j)
  have e (m : ℕ × ℕ → ℝ) : leafPair s f m = m j := by simp [leafPair,s,f]
  have gj : g j = 0 := by cases j; simp [g,predictive]
  have eg (m : ℕ × ℕ → ℝ) : leafPair s g m = ∑ i ∈ parentStates j, g i * m i := by
    by_cases hj : j ∈ parentStates j
    · simp [leafPair,s,Finset.insert_eq_of_mem hj]
    · simp [leafPair,s,hj,gj]
  rw [e,e,eg] at h
  by_cases hj : j = (0,0)
  · simpa [f,g,hj] using h
  · simpa [f,g,hj,Ne.symm hj] using h

omit [IsProbabilityMeasure μ] in
theorem leaf_limit_no_root {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ))) :
    x.2.2.1 (0,0) = 0 := by
  apply leaf_limit_eq μ (fun y => y.2.2.1 (0,0)) (by fun_prop) (by intros; rfl) _ hx
  rintro _ ⟨N,t,a,_,rfl⟩
  have H : terminalSum μ N t (Pi.single (0,0) 1) = 0 := by
    have H (l n k : ℕ) (hn : 0 < n) (b : StopTree l) :
        treeInformation (fun i j => wordProb μ i j *
          (Pi.single (0,0) 1 : (ℕ × ℕ) → ℝ) (i,j)) l n k b = 0 := by
      induction l generalizing n k with
      | zero => simp [treeInformation,hn.ne']
      | succ l ih =>
        cases b with
        | none => simp [treeInformation,hn.ne']
        | some b =>
          simp only [treeInformation,ih (n+1) _ (by omega), add_zero]
    exact (congrArg₂ (· + ·) (H N 1 0 (by decide) t.1) (H N 1 1 (by decide) t.2)).trans (zero_add _)
  simp only [leafData,H,zero_div]

/-- Every feasible limit with a nonzero response has positive activation. -/
theorem leaf_start_pos {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (h : BoundedDirection) (hp : x.1 h ≠ 0) : 0 < x.2.1 := by
  have hbox := leaf_limit_box μ hx
  have h₀ : 0 ≤ x.2.1 := hbox.1.1
  apply h₀.lt_of_ne
  intro hz
  apply hp
  have hh (i : ℕ × ℕ) : x.2.2.1 i = 0 := by
    have ht := leaf_limit_mass μ hx {i}
    simp only [leafPair,Finset.sum_singleton,Pi.one_apply,one_mul] at ht
    exact le_antisymm (ht.trans hz.ge) (hbox.1.2.1 i)
  have he (i : ℕ × ℕ) : x.2.2.2.2 i = 0 := by
    rw [leaf_limit_factor μ hx i,hh,zero_mul]
  have ht := leaf_limit_pair μ hx h
  simp only [he,mul_zero] at ht
  exact ht.unique hasSum_zero

/-- Ratio of stopping mass to incoming mass is a valid randomized decision,
also on unreachable states. -/
theorem stop_ratio {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u/(u+v) ∈ Set.Icc (0:ℝ) 1 ∧ (u+v)*(u/(u+v)) = u ∧
      (u+v)*(1-u/(u+v)) = v := by
  by_cases he : u+v = 0
  · have h₁ : u = 0 := by linarith
    have h₂ : v = 0 := by linarith
    simp [h₁,h₂]
  have hp := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm he)
  have hm := mul_div_cancel₀ u he
  exact ⟨⟨div_nonneg hu hp.le,(div_le_one hp).mpr (by linarith)⟩,hm,by rw [mul_sub,hm];ring⟩

end ThresholdHC.SharpConstants
end

/-! Section 8, attainment by a single count-state stopping rule.
The witness has a probability of stopping at each state and a real score.
Its terminal law sums to one, so no mass escapes to infinite time. The
pairing is an absolutely summable identity for every bounded direction. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- The expected stopped value of a nonnegative harmonic test with root
one is at most the initial mass. Applied to a likelihood ratio, this rules
out excess total probability after changing the sign law. -/
theorem leaf_limit_harmonic {x : LeafSpace} (hx : x ∈ closure (convexHull ℝ (leafSet μ)))
    (f : ℕ × ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (h₀ : f (0,0) = 1)
    (hh : ∀ n k, k ≤ n → wordProb μ n k * f (n,k) = wordProb μ (n+1) k * f (n+1,k) +
      wordProb μ (n+1) (k+1) * f (n+1,k+1)) (s : Finset (ℕ × ℕ)) :
    leafPair s f x.2.2.1 ≤ x.2.1 := by
  rw [← sub_nonpos]
  apply leaf_limit_le μ (fun y => leafPair s f y.2.2.1 - y.2.1) 0 (by fun_prop) _ _ hx
  · intro y z u v
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,leafPair_mix,smul_eq_mul]
    ring
  · rintro _ ⟨N,t,a,_,rfl⟩
    simp only [leafData,leafPair_linear,sub_nonpos]
    apply div_le_div_of_nonneg_right _ (rootWork_pos μ N t).le
    have H := add_right_cancel (finite_flow_identity μ N t f f hh)
    rw [← h₀,← H]
    apply terminalSum_mono
    intro i _
    split
    · exact le_rfl
    · exact hf i

/-- Normalize by conditioning on the first flip. The sign of the score can
subsequently be randomized together with a reflection of the flips. -/
theorem oneCoin_attainment {C : ℝ} (hC : 0 < C) (hdual : oneCoinDual μ ≤ ENNReal.ofReal C) :
    ∃ (l : ℝ) (A B Z : ℕ × ℕ → ℝ),
      0 < l ∧ l ≤ 1 ∧ (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      (∃ W : ℝ, HasSum (fun i => (i.1:ℝ) * A i) W ∧ W ≤ 1/l) ∧
      (∃ V : ℝ, HasSum (fun i => Z i ^ 2 * A i) V ∧ V ≤ l*C) ∧
      (∀ f : ℕ × ℕ → ℝ, (∀ i, 0 ≤ f i) → f (0,0) = 1 →
        (∀ n k, k ≤ n → wordProb μ n k * f (n,k) = wordProb μ (n+1) k * f (n+1,k) +
          wordProb μ (n+1) (k+1) * f (n+1,k+1)) →
        ∀ s : Finset (ℕ × ℕ), leafPair s f A ≤ 1) ∧
      ∀ h : BoundedDirection,
        HasSum (fun i => wordPosterior μ h.val i.1 i.2 * (Z i * A i)) ((∫ d, h.val d ∂μ)/2) := by
  obtain ⟨x,hx,he⟩ := leaf_closure_lift μ (constant_in_response_closure μ hC hdual)
  let l := x.2.1
  let A (i : ℕ × ℕ) := x.2.2.1 i / l
  let B (i : ℕ × ℕ) := x.2.2.2.1 i / l
  let v (i : ℕ × ℕ) := x.2.2.2.2 i / x.2.2.1 i
  let Z (i : ℕ × ℕ) := l * Real.sqrt C * v i
  let e : BoundedDirection := ⟨fun _ => 1, measurable_const, 1, fun _ => by simp⟩
  have hp : 0 < l := leaf_start_pos μ hx e (by
    rw [he]
    simp [e,Real.sqrt_pos.mpr hC |>.ne'])
  have ht := leaf_limit_box μ hx
  have h₀ (i : ℕ × ℕ) : 0 ≤ A i ∧ 0 ≤ B i :=
    ⟨div_nonneg (ht.1.2.1 i) hp.le,div_nonneg (ht.1.2.2.1 i) hp.le⟩
  refine ⟨l,A,B,Z,hp,ht.2.1,h₀,?_,?_,?_,fun i => stop_ratio (h₀ i).1 (h₀ i).2,?_,?_,?_,?_⟩
  · simp [A,leaf_limit_no_root μ hx]
  · have H := (leaf_limit_total μ hx).div_const l
    rwa [show x.2.1 / l = 1 from div_self hp.ne'] at H
  · intro j
    unfold A B
    rw [← add_div,leaf_limit_balance μ hx j,add_div,Finset.sum_div]
    simp only [mul_div_assoc]
    split <;> simp [show x.2.1 = l from rfl, hp.ne']
  · have H (s : Finset (ℕ × ℕ)) : (∑ i ∈ s, (i.1:ℝ) * A i) ≤ 1/l := by
      simp only [A,← mul_div_assoc, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right (leaf_limit_work μ hx s) hp.le
    have hs := summable_of_sum_le (fun i => mul_nonneg (Nat.cast_nonneg _) (h₀ i).1) H
    exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le H⟩
  · have H (s : Finset (ℕ × ℕ)) : (∑ i ∈ s, Z i ^ 2 * A i) ≤ l*C := by
      calc
        _ = l*C * leafPair s (fun i => v i ^ 2) x.2.2.1 := by
          unfold leafPair
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          unfold Z A
          rw [mul_pow,mul_pow,Real.sq_sqrt hC.le]
          field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) (leaf_limit_score_moment μ hx s)
    have hs := summable_of_sum_le (fun i => mul_nonneg (sq_nonneg _) (h₀ i).1) H
    exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le H⟩
  · intro f hf h₀' hh s
    simp only [leafPair,A,← mul_div_assoc,← Finset.sum_div]
    exact (div_le_one hp).mpr (leaf_limit_harmonic μ hx f hf h₀' hh s)
  · intro h
    have H := (leaf_limit_pair μ hx h).mul_left (Real.sqrt C)
    rw [he] at H
    convert H using 1
    · funext i
      unfold Z A
      rw [leaf_limit_factor μ hx i]
      change _ = Real.sqrt C * (wordPosterior μ h.val i.1 i.2 * (x.2.2.1 i * v i))
      field_simp
    · have hpos := Real.sqrt_pos.mpr hC
      field_simp

end ThresholdHC.SharpConstants
end

/-! Running the count rule on the original or complemented flips, each
with probability 1/2. Branch masses are computed from the actual word
likelihoods. In each pair of terminal states the output is 1/2 ± Z. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Joint probability of choosing one orientation and stopping at state i.
In the complemented orientation use the sign law 1-q. -/
def orientedMass (q : Gap → ℝ) (A : ℕ × ℕ → ℝ) (i : ℕ × ℕ) : ℝ :=
  (A i / 2) * (wordLaw μ q i.1 i.2 / wordProb μ i.1 i.2)

theorem oriented_pair (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) (A : ℕ × ℕ → ℝ) (ha : ∀ i, 0 ≤ A i)
    (hn : ∀ i, wordProb μ i.1 i.2 = 0 → A i = 0) (i : ℕ × ℕ) :
    let l := orientedMass μ q A i
    let r := orientedMass μ (fun d => 1 - q d) A i
    0 ≤ l ∧ 0 ≤ r ∧ l+r = A i ∧
      l-r = A i * wordPosterior μ (fun d => 2*q d-1) i.1 i.2 := by
  let h (d : Gap) := 2*q d-1
  have hh : Measurable h := by unfold h;fun_prop
  have hb (d : Gap) : |h d| ≤ 1 := by
    unfold h
    exact abs_le.mpr ⟨by linarith [(hq d).1],by linarith [(hq d).2]⟩
  have he := wordLaw_tilt μ hh hb 1 i.1 i.2
  have hf := wordLaw_tilt μ hh hb (-1) i.1 i.2
  rw [show (fun d => (1 + 1 * h d) / 2) = q by funext; unfold h;ring] at he
  rw [show (fun d => (1 + -1 * h d) / 2) = (fun d => 1-q d) by funext; unfold h;ring] at hf
  dsimp only [orientedMass]
  by_cases hz : wordProb μ i.1 i.2 = 0
  · simp [hn i hz]
  rw [he,hf,mul_div_cancel_left₀ _ hz,mul_div_cancel_left₀ _ hz]
  have h₁ := (abs_le.mp (wordPosterior_bound μ hb i.1 i.2)).1
  have h₂ := (abs_le.mp (wordPosterior_bound μ hb i.1 i.2)).2
  exact ⟨mul_nonneg (div_nonneg (ha i) (by norm_num)) (by linarith),
    mul_nonneg (div_nonneg (ha i) (by norm_num)) (by linarith),by ring,by unfold h;ring⟩

theorem oriented_likelihood (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) :
    let f := fun i : ℕ × ℕ => wordLaw μ q i.1 i.2 / wordProb μ i.1 i.2
    (∀ i, 0 ≤ f i) ∧ f (0,0) = 1 ∧
    (∀ n k, wordProb μ n k * f (n,k) = wordLaw μ q n k) ∧
    (∀ n k, k ≤ n → wordLaw μ q (n+1) k + wordLaw μ q (n+1) (k+1) = wordLaw μ q n k) := by
  let h (d : Gap) := 2*q d-1
  have hh : Measurable h := by unfold h;fun_prop
  have hb (d : Gap) : |h d| ≤ 1 := by
    unfold h
    exact abs_le.mpr ⟨by linarith [(hq d).1],by linarith [(hq d).2]⟩
  have he : (fun d => (1 + 1 * h d) / 2) = q := by funext; unfold h;ring
  have H (n k : ℕ) := wordLaw_tilt μ hh hb 1 n k
  simp only [he] at H
  simp only [one_mul] at H
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    dsimp only
    rw [H]
    exact div_nonneg (mul_nonneg (wordProb_nonneg μ _ _)
      (by linarith [(abs_le.mp (wordPosterior_bound μ hb i.1 i.2)).1])) (wordProb_nonneg μ _ _)
  · change wordLaw μ q 0 0 / wordProb μ 0 0 = 1
    rw [wordProb_root,← he,wordLaw_tilt_root μ hh hb]
    norm_num
  · intro n k
    by_cases hz : wordProb μ n k = 0
    · simp [H,hz]
    · exact mul_div_cancel₀ _ hz
  · intro n k hk
    simpa only [he] using wordLaw_tilt_children μ hh hb 1 n k hk

/-- Under every measurable sign law the reflected call is unbiased. Its
variance and work have a product at most C. The same A, B and Z work
simultaneously for all laws. -/
theorem oneCoin_reflection {C : ℝ} (hC : 0 < C) (hdual : oneCoinDual μ ≤ ENNReal.ofReal C) :
    ∃ (A B Z : ℕ × ℕ → ℝ) (W V : ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      W * V ≤ C ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let L := orientedMass μ q A
        let R := orientedMass μ (fun d => 1 - q d) A
        (∀ i, 0 ≤ L i ∧ 0 ≤ R i ∧ L i + R i = A i) ∧
        HasSum L (1/2) ∧ HasSum R (1/2) ∧
        HasSum (fun i => (i.1:ℝ) * (L i + R i)) W ∧
        HasSum (fun i => (1/2 + Z i) * L i + (1/2 - Z i) * R i) (signMean μ q) ∧
        HasSum (fun i => (1/2 + Z i - signMean μ q)^2 * L i +
          (1/2 - Z i - signMean μ q)^2 * R i) (V - (signMean μ q - 1/2)^2) := by
  obtain ⟨l,A,B,Z,hl,_,h₀,hroot,ht,hflow,hratio,⟨W,hw,hw'⟩,⟨V,hv,hv'⟩,hharm,hp⟩ :=
    oneCoin_attainment μ hC hdual
  have hn (i : ℕ × ℕ) (hz : wordProb μ i.1 i.2 = 0) : A i = 0 := by
    have H := hflow i
    have he : i ≠ (0,0) := by
      rintro rfl
      simp [wordProb_root] at hz
    simp [he,predictive,hz] at H
    linarith [(h₀ i).1,(h₀ i).2]
  refine ⟨A,B,Z,W,V,h₀,hroot,ht,hflow,hratio,?_,?_⟩
  · have hV : 0 ≤ V := by
      rw [← hv.tsum_eq]
      exact tsum_nonneg (fun i => mul_nonneg (sq_nonneg _) (h₀ i).1)
    exact (mul_le_mul hw' hv' hV (by positivity)).trans (by field_simp; exact le_rfl)
  have hor (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) :
      ∃ u : ℝ, HasSum (orientedMass μ q A) u ∧ u ≤ 1/2 := by
    obtain ⟨hf,h₀',he,hc⟩ := oriented_likelihood μ q hm hq
    have H := hharm _ hf h₀' (by intro n k hk;rw [he,he,he,hc n k hk])
    have hd (s : Finset (ℕ × ℕ)) : ∑ i ∈ s, orientedMass μ q A i ≤ 1/2 := by
      apply le_trans _ (div_le_div_of_nonneg_right (H s) (by norm_num : (0:ℝ) ≤ 2))
      unfold leafPair
      rw [Finset.sum_div]
      exact le_of_eq (Finset.sum_congr rfl (fun i _ => by unfold orientedMass; ring))
    have hs := summable_of_sum_le (fun i =>
      mul_nonneg (div_nonneg (h₀ i).1 (by norm_num : (0:ℝ) ≤ 2)) (hf i)) hd
    exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le hd⟩
  intro q hm hq
  let L := orientedMass μ q A
  let R := orientedMass μ (fun d => 1 - q d) A
  let h (d : Gap) := 2*q d-1
  have hb (d : Gap) : |h d| ≤ 1 := by
    unfold h
    exact abs_le.mpr ⟨by linarith [(hq d).1],by linarith [(hq d).2]⟩
  have hc := oriented_pair μ q hm hq A (fun i => (h₀ i).1) hn
  have he (i : ℕ × ℕ) : L i + R i = A i := (hc i).2.2.1
  have hd (i : ℕ × ℕ) : L i - R i = A i * wordPosterior μ h i.1 i.2 := (hc i).2.2.2
  have hq' : Integrable q μ := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [] with d
    rw [Real.norm_of_nonneg (hq d).1]
    exact (hq d).2
  let δ := signMean μ q - 1/2
  have H := hp ⟨h,by unfold h; fun_prop,1,hb⟩
  have hi : (∫ d, h d ∂μ) / 2 = δ := by
    unfold h δ signMean
    rw [integral_sub (hq'.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
    ring
  have H' : HasSum (fun i => Z i * (L i - R i)) δ := by
    convert H using 1
    · funext i
      rw [hd]
      dsimp only
      ring
    exact hi.symm
  obtain ⟨u,hu,hu'⟩ := hor q hm hq
  obtain ⟨v,hv₀,hv₀'⟩ := hor (fun d => 1-q d) (by fun_prop)
    (fun d => ⟨by linarith [(hq d).2],by linarith [(hq d).1]⟩)
  have he' : (fun i => L i + R i) = A := funext he
  have huv : HasSum (fun i => L i + R i) (u+v) := hu.add hv₀
  rw [he'] at huv
  have hs := huv.unique ht
  rw [show u = 1/2 by linarith] at hu
  rw [show v = 1/2 by linarith] at hv₀
  refine ⟨fun i => ⟨(hc i).1,(hc i).2.1,he i⟩,hu,hv₀,?_,?_,?_⟩
  · change HasSum (fun i => (i.1:ℝ) * (L i + R i)) W
    simp_rw [he]
    exact hw
  · convert (ht.mul_left (1/2:ℝ)).add H' using 1
    · funext i
      rw [← he i]
      unfold L R
      ring
    · unfold δ
      ring
  · convert (hv.sub (H'.mul_left (2*δ))).add (ht.mul_left (δ^2)) using 1
    · funext i
      rw [← he i]
      unfold L R δ
      ring
    · unfold δ
      ring

end ThresholdHC.SharpConstants
end

/-! Bayesian change of law of the actual count-state rule. This includes
null words, impossible continuations, and a sign law reaching either endpoint.
Both orientations use the very same stopping probabilities. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

def signPredictive (q : Gap → ℝ) (i j : ℕ × ℕ) : ℝ :=
  if j = (i.1+1,i.2) ∨ j = (i.1+1,i.2+1)
  then wordLaw μ q j.1 j.2 / wordLaw μ q i.1 i.2 else 0

theorem signPredictive_children (q : Gap → ℝ) (hm : Measurable q)
    (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) (n k : ℕ) (hk : k ≤ n)
    (hp : wordLaw μ q n k ≠ 0) :
    0 ≤ signPredictive μ q (n,k) (n+1,k) ∧ 0 ≤ signPredictive μ q (n,k) (n+1,k+1) ∧
    signPredictive μ q (n,k) (n+1,k) + signPredictive μ q (n,k) (n+1,k+1) = 1 := by
  obtain ⟨hf,_,he,hc⟩ := oriented_likelihood μ q hm hq
  have H (a b : ℕ) : 0 ≤ wordLaw μ q a b := by
    rw [← he]
    exact mul_nonneg (wordProb_nonneg μ a b) (hf (a,b))
  simp only [signPredictive, true_or, or_true, ite_true, ← add_div, hc n k hk, div_self hp]
  exact ⟨div_nonneg (H _ _) (H _ _),div_nonneg (H _ _) (H _ _),trivial⟩

omit [IsProbabilityMeasure μ] in
theorem continuation_valid (A B : ℕ × ℕ → ℝ) (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    (n k : ℕ) (hk : n < k) : B (n,k) = 0 := by
  induction n generalizing k with
  | zero =>
    have H := hf (0,k)
    have h (i : ℕ × ℕ) : predictive μ i (0,k) = 0 := by simp [predictive]
    simp [h,hk.ne'] at H
    linarith [(hn (0,k)).1,(hn (0,k)).2]
  | succ n ih =>
    have H := hf (n+1,k)
    have h (i : ℕ × ℕ) : predictive μ i (n+1,k) * B i = 0 := by
      unfold predictive
      split
      · next he =>
        have hi : i.1 = n ∧ n < i.2 := by
          simp only [Prod.mk.injEq] at he
          omega
        have hB := ih i.2 hi.2
        rw [← hi.1] at hB
        rw [Prod.mk.eta] at hB
        rw [hB,mul_zero]
      · exact zero_mul _
    simp [h] at H
    linarith [(hn (n+1,k)).1,(hn (n+1,k)).2]

/-- Joint flow of one branch of the fair reflection mixture. Its initial
mass is 1/2. For the other branch apply this to the complementary sign law. -/
theorem oriented_transition (A B : ℕ × ℕ → ℝ) (hn : ∀ i, 0 ≤ A i ∧ 0 ≤ B i)
    (hf : ∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
      ∑ i ∈ parentStates j, predictive μ i j * B i)
    (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    (j : ℕ × ℕ) :
    let a := orientedMass μ q A
    let b := orientedMass μ q B
    0 ≤ a j ∧ 0 ≤ b j ∧
    a j + b j = (if j = (0,0) then 1/2 else 0) +
      (∑ i ∈ parentStates j, signPredictive μ q i j * b i) ∧
    (a j + b j) * (A j / (A j + B j)) = a j ∧
    (a j + b j) * (1 - A j / (A j + B j)) = b j := by
  obtain ⟨hu,h₀,he,hc⟩ := oriented_likelihood μ q hm hq
  have hw (n k : ℕ) : 0 ≤ wordLaw μ q n k := by
    rw [← he]
    exact mul_nonneg (wordProb_nonneg μ n k) (hu (n,k))
  let r (i : ℕ × ℕ) := wordLaw μ q i.1 i.2 / wordProb μ i.1 i.2
  have trans (i : ℕ × ℕ) :
      (predictive μ i j * B i) * r j = signPredictive μ q i j * (B i * r i) := by
    by_cases hi : i.2 ≤ i.1
    · unfold predictive signPredictive
      split
      · next h =>
        by_cases hp : wordProb μ j.1 j.2 = 0
        · have hz := he j.1 j.2
          simp [hp] at hz
          simp [r,hp,hz.symm]
        by_cases ht : wordLaw μ q i.1 i.2 = 0
        · have hc' := hc _ _ hi
          have hz : wordLaw μ q j.1 j.2 = 0 := by
            rcases h with rfl|rfl <;> dsimp only <;>
              linarith [hw (i.1+1) i.2, hw (i.1+1) (i.2+1)]
          simp [r,ht,hz]
        by_cases hp' : wordProb μ i.1 i.2 = 0
        · simp [r,hp']
        unfold r
        field_simp
      · simp
    · have hB : B i = 0 := continuation_valid μ A B hn hf i.1 i.2 (lt_of_not_ge hi)
      simp [hB]
  obtain ⟨_,hs,hs'⟩ := stop_ratio (hn j).1 (hn j).2
  dsimp only [orientedMass]
  refine ⟨mul_nonneg (div_nonneg (hn j).1 (by norm_num)) (hu j),
    mul_nonneg (div_nonneg (hn j).2 (by norm_num)) (hu j),?_,?_,?_⟩
  · have H := congrArg (fun z : ℝ => z * r j) (hf j)
    rw [add_mul,add_mul,Finset.sum_mul] at H
    simp_rw [trans] at H
    have H₀ : (if j = (0,0) then (1:ℝ) else 0) * r j = if j = (0,0) then 1 else 0 := by
      by_cases hj : j = (0,0)
      · subst j
        simp only [ite_true,one_mul]
        exact h₀
      · simp [hj]
    rw [H₀] at H
    calc
      _ = (A j * r j + B j * r j)/2 := by unfold r;ring
      _ = _ := by
        rw [H,add_div,Finset.sum_div]
        congr 1
        · split <;> ring
        · apply Finset.sum_congr rfl
          intro i _
          unfold r
          ring
  · linarith only [congrArg (fun z : ℝ => z * (wordLaw μ q j.1 j.2 / wordProb μ j.1 j.2)) hs]
  · linarith only [congrArg (fun z : ℝ => z * (wordLaw μ q j.1 j.2 / wordProb μ j.1 j.2)) hs']

end ThresholdHC.SharpConstants
end

/-! Section 8. The finite-moment case, compiled from the heat bound,
support and compactness arguments, likelihood identities, and the direct
strict oracle comparison. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap signMean)

/-- A finite reciprocal moment is the only hypothesis on the gap law.
The dual is positive and finite. Its oracle comparison is strict precisely
off the point masses. The witnesses A,B,Z are the stopped and continuing
reference masses and the score of one randomized rule on counts. In either
orientation the transition law is given by `oriented_transition`. Its two
branch masses each sum to one half under every sign law. -/
theorem oneCoin_finite_inverse_moment (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    let C := (oneCoinDual μ).toReal
    let I := ∫ d : Gap, (d:ℝ)⁻¹ ∂μ
    oneCoinDual μ < ⊤ ∧ 0 < C ∧ I^2 / 16 ≤ C ∧
    (C = I^2 / 16 ↔ ∃ d, μ = Measure.dirac d) ∧
    ∃ (A B Z : ℕ × ℕ → ℝ) (W V : ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      W * V ≤ C ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let L := orientedMass μ q A
        let R := orientedMass μ (fun d => 1 - q d) A
        (∀ i, 0 ≤ L i ∧ 0 ≤ R i ∧ L i + R i = A i) ∧
        HasSum L (1/2) ∧ HasSum R (1/2) ∧
        HasSum (fun i => (i.1:ℝ) * (L i + R i)) W ∧
        HasSum (fun i => (1/2 + Z i) * L i + (1/2 - Z i) * R i) (signMean μ q) ∧
        HasSum (fun i => (1/2 + Z i - signMean μ q)^2 * L i +
          (1/2 - Z i - signMean μ q)^2 * R i) (V - (signMean μ q - 1/2)^2) := by
  let I := ∫ d : Gap, (d:ℝ)⁻¹ ∂μ
  let C := (oneCoinDual μ).toReal
  have ht := oneCoinDual_lt_top μ hI
  have he : ENNReal.ofReal C = oneCoinDual μ := ENNReal.ofReal_toReal ht.ne
  obtain ⟨hu,heq⟩ := oneCoinDual_oracle μ hI
  have hi : 0 < I := by
    have h₀ (d : Gap) : 0 ≤ (d:ℝ)⁻¹ := inv_nonneg.mpr d.property.1.le
    apply (integral_nonneg h₀).lt_of_ne
    intro hz
    obtain ⟨d,hd⟩ := ((integral_eq_zero_iff_of_nonneg h₀ hI).mp hz.symm).exists
    exact (inv_pos.mpr d.property.1).ne' hd
  have hc : 0 ≤ C := ENNReal.toReal_nonneg
  have h₁ : I^2 / 16 ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hc).mp (hu.trans he.ge)
  have h₂ : 0 < C := lt_of_lt_of_le (by positivity) h₁
  refine ⟨ht,h₂,h₁,?_,oneCoin_reflection μ h₂ he.ge⟩
  change C = I^2/16 ↔ _
  constructor
  · intro h
    apply heq.mp
    exact he.symm.trans (congrArg ENNReal.ofReal h)
  · intro h
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (he.trans (heq.mpr h)).le) h₁

end ThresholdHC.SharpConstants
end
