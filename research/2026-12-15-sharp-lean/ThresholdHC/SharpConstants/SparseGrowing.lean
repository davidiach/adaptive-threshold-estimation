import ThresholdHC.SharpConstants.SparseLong
import ThresholdHC.SharpConstants.SparseScan

/-!
# Rare deterministic coins. Uniform order in the transition window

A single downweighted unanimity trial gives a simple lower bound uniform in
both the rare mass and the cap. The common-sign prior supplies the reverse
order. These bounds establish the transition scale without identifying
the exact renewal coefficient.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

private theorem powers_comparison {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (m : ℕ) :
    (1/2+e^2)^m ≤ (1/2:ℝ)^m + 4*e^2 ∧
    (1/2-e^2)^m ≤ (1/2+e^2)^m ∧ (1/2+e^2)^m - (1/2-e^2)^m ≤ 8*e^2 := by
  have he₀ := he.1
  have he₁ := he.2
  have hh : 0 ≤ 1/2-e^2 := by nlinarith
  have h₀ : 0 ≤ 1/2+e^2 := by positivity
  have hu : 1/2+e^2 ≤ 1 := by linarith
  induction m with
  | zero => simp [sq_nonneg]
  | succ m ih =>
    have hp := pow_le_one₀ h₀ hu (n := m)
    have hq := pow_le_one₀ hh (show 1/2-e^2 ≤ 1 by linarith [sq_nonneg e]) (n := m)
    have h₁ := mul_le_mul_of_nonneg_right hp (sq_nonneg e)
    have h₂ := mul_le_mul_of_nonneg_right hq (sq_nonneg e)
    refine ⟨?_,pow_le_pow_left₀ hh (by linarith [sq_nonneg e]) _,?_⟩
    · rw [pow_succ _ m, pow_succ (1/2:ℝ) m]
      linarith only [ih.1,h₁,sq_nonneg e]
    · rw [pow_succ _ m,pow_succ (1/2-e^2) m]
      linarith only [ih.2.2,h₁,h₂,sq_nonneg e]

theorem critical_trial_moments {e a : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (b : ℝ) (k : ℕ) :
    |trialMean e a b k - e*b| ≤ 8*e^2 ∧
    trialSecond e k ≤ e + 2*(1/2:ℝ)^(k+1) + 8*e^2 := by
  have hu : 0 ≤ 1-e := by linarith [he.2]
  have hv : 1-e ≤ 1 := by linarith [he.1]
  have hh : 0 ≤ 1/2-e^2 := by nlinarith [he.1,he.2]
  obtain ⟨hp,hq,hr⟩ := powers_comparison he (k+1)
  constructor
  · rw [trialMean,add_sub_cancel_left,abs_mul,abs_mul,abs_of_nonneg hu,
      abs_of_nonneg (sub_nonneg.mpr hq)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hq)
      ((mul_le_of_le_one_right hu (abs_le.mpr ha)).trans hv)).trans hr
  · rw [trialSecond]
    linarith only [hp,hq,mul_le_of_le_one_left
      (show 0 ≤ (1/2+e^2)^(k+1)+(1/2-e^2)^(k+1) by positivity) hv]


private theorem weighted_uniform {e a b t : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) (k : ℕ)
    (ht : t ∈ Icc (0:ℝ) 1) (h : t*(e+2*(1/2:ℝ)^(k+1)) = e) :
    t*e-25*e^2 ≤
      1 - (target e a b ^ 2 - (2*t*target e a b*trialMean e a b k - t^2*trialSecond e k)) := by
  obtain ⟨hm,hs⟩ := critical_trial_moments he ha b k
  have h₁ := target_shrink he ha hb ht
  have h₂ := target_abs (e := e) ⟨he.1.le,he.2.le⟩ ha hb
  have h₃ : |t*target e a b*(trialMean e a b k-e*b)| ≤ 8*e^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right ht.1 h₂).trans ht.2)).trans hm
  have h₄ : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  linarith only [h₁,(abs_le.mp h₃).1,mul_le_mul_of_nonneg_left hs (sq_nonneg t),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg e),congrArg (fun x => t*x) h]

/-- At every cap m ≥ 1 and every e in the model, with z = e 2^m. -/
theorem critical_achievable {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) :
    e*2^m/(e*2^m+2)*e - 25*e^2 ∈ improvements m e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let t := e*2^(k+1)/(e*2^(k+1)+2)
  have he₀ := he.1
  have ht : t ∈ Icc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have h : t*(e+2*(1/2:ℝ)^(k+1)) = e := by
    unfold t
    rw [div_pow,one_pow]
    field_simp
  refine ⟨_,scan_risks e t (k+1) k 0 1 (by simp),fun a ha b hb => ?_⟩
  rw [scan_moments]
  simpa [attempts,t] using weighted_uniform he ha hb k ht h

/-- Uniform two-sided bounds. The single trial suffices for order, even
though it need not attain the renewal coefficient. -/
theorem critical_bounds {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) :
    e*2^m/(e*2^m+2) - 25*e ≤ hardGain m e/e ∧
    hardGain m e/e ≤ 2 + 8*(e*2^m)*e^2 := by
  have he₀ := he.1
  have ht := critical_achievable hm he
  have hu := long_prior m (e := e) ⟨he.1.le,he.2.le⟩
  have hlo := le_csSup (show BddAbove (improvements m e) from ⟨_,hu⟩) ht
  have hhi := csSup_le ⟨_,ht⟩ hu
  have hp : (m:ℝ) ≤ 2^m := by
    clear hm ht hu hlo hhi
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.cast_succ,pow_succ]
      have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)
      linarith only [h,ih]
  rw [le_div_iff₀ he₀,div_le_iff₀ he₀,hardGain]
  constructor <;> linarith only [hlo,hhi,mul_le_mul_of_nonneg_right hp (pow_nonneg he₀.le 4)]

/-- On every compact subinterval of positive transition scales z = e 2^m,
the signed improvement has order e, uniformly without a limiting z. -/
theorem critical_order {u v : ℝ} (hu : 0 < u) (_hv : u ≤ v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ m : ℕ, 1 ≤ m →
      e*2^m ∈ Icc u v → c*e ≤ hardGain m e ∧ hardGain m e ≤ 3*e := by
  let c := u/(u+2)/2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs : ∀ᶠ e in 𝓝[>] (0:ℝ), 8*v*e^2 < 1 :=
    ((he.pow 2).const_mul _).eventually (gt_mem_nhds (by norm_num))
  have hr : ∀ᶠ e in 𝓝[>] (0:ℝ), 25*e < c :=
    (he.const_mul 25).eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hs,hr] with e (he₀ : 0 < e) he₁ hs' hr' m hm hm'
  have ht : u/(u+2) ≤ e*2^m/(e*2^m+2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm'.1]
  obtain ⟨hl,hh⟩ := critical_bounds hm (e:=e) ⟨he₀,he₁⟩
  rw [← le_div_iff₀ he₀, ← div_le_iff₀ he₀]
  constructor
  · unfold c at *
    linarith only [hr',hl,ht]
  · linarith only [hh,hs',mul_le_mul_of_nonneg_right hm'.2 (sq_nonneg e)]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Common-sign prior under an expected work constraint

The affinity at a prefix is discounted once per read. Its loss is
charged against actual expected work, even for an arbitrarily
randomized sampling tree. This also settles the growing-budget limit.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory Filter
open scoped Topology

private def revealPotential (e : ℝ) (T : Tape) :=
  (1-e)^2 * (2*(blendLaw e T * (1-4*e^4)^flips T) -
    (likelihood e 1 0 T + likelihood e (-1) 0 T)/2)

private theorem reveal_step {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) (T : Tape) (i : ℕ) :
    revealPotential e T ≤
    (revealPotential e (read T i true) + revealPotential e (read T i false))/2 +
      8*e^4*((likelihood e 1 0 T + likelihood e (-1) 0 T)/2) := by
  let M := (likelihood e 1 0 T + likelihood e (-1) 0 T)/2
  obtain ⟨hp,hn,ha⟩ := tape_affinity T he
  have hm : 0 ≤ M := by unfold M; positivity
  have hw : blendLaw e T * (1-4*e^4)^flips T ≤ M := by
    refine le_of_sq_le_sq ?_ hm
    unfold M
    nlinarith only [ha,sq_nonneg (likelihood e 1 0 T - likelihood e (-1) 0 T)]
  have he' : (1-e)^2 ≤ 1 := by nlinarith [he.1,he.2]
  have hu := (mul_le_mul_of_nonneg_left hw (sq_nonneg (1-e))).trans
    (mul_le_of_le_one_left hm he')
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*e^4 by positivity)
  have heq : (revealPotential e (read T i true) + revealPotential e (read T i false))/2 =
      revealPotential e T - 8*e^4*((1-e)^2 * (blendLaw e T * (1-4*e^4)^flips T)) := by
    unfold revealPotential
    rw [flips_read,flips_read,pow_succ _ (flips T),← blend_split e T i,
      ← likelihood_split e 1 0 T i,← likelihood_split e (-1) 0 T i]
    ring
  rw [heq]
  unfold M at hv
  linarith only [hv]

theorem Trial.common_prior {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) {T : Tape}
    {c f : ℝ → ℝ → ℝ} (h : Trial e T c f) :
    (1-e)^2 * (2*(blendLaw e T * (1-4*e^4)^flips T) -
        (likelihood e 1 0 T + likelihood e (-1) 0 T)/2) ≤
      (f 1 0 + f (-1) 0)/2 + 8*e^4*((c 1 0 + c (-1) 0)/2) := by
  change revealPotential e T ≤ _
  induction h with
  | stop T z =>
    simpa only [revealPotential,risk,zero_add,zero_div,mul_zero,add_zero] using
      common_tree (flips T) 0 he () z T rfl
  | @flip i T c d f g _ _ ih₁ ih₂ =>
    linarith only [reveal_step he T i,ih₁,ih₂]
  | mix p hp _ _ ih₁ ih₂ =>
    linarith only [mul_le_mul_of_nonneg_left ih₁ hp.1,
      mul_le_mul_of_nonneg_left ih₂ (sub_nonneg.mpr hp.2)]
  | @random T Ω _ μ _ c f _ hc hf ih =>
    have h₁ := hf 1 (by norm_num) 0 (by norm_num)
    have h₂ := hf (-1) (by norm_num) 0 (by norm_num)
    have h₃ := hc 1 (by norm_num) 0 (by norm_num)
    have h₄ := hc (-1) (by norm_num) 0 (by norm_num)
    have h₅ : Integrable (fun ω => (f ω 1 0 + f ω (-1) 0)/2) μ :=
      (h₁.add h₂).div_const _
    have h₆ : Integrable (fun ω => 8*e^4*((c ω 1 0 + c ω (-1) 0)/2)) μ :=
      ((h₃.add h₄).div_const _).const_mul _
    have ht := integral_mono (integrable_const (revealPotential e T)) (h₅.add h₆) ih
    simp only [Pi.add_apply,integral_const,probReal_univ,one_smul] at ht
    rw [integral_add h₅ h₆, integral_const_mul, integral_div, integral_div,
      integral_add h₁ h₂,integral_add h₃ h₄] at ht
    exact ht

theorem expected_long_prior {e B : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) :
    ∀ g ∈ expectedImprovements B e, g ≤ 2*e + 8*B*e^4 := by
  rintro g ⟨c,f,h,hg⟩
  have hh := h.common_prior he
  simp only [blendLaw,likelihood,flips,List.map_nil,List.prod_nil,List.sum_nil,pow_zero] at hh
  obtain ⟨hc₁,hf₁⟩ := hg 1 (by norm_num) 0 (by norm_num)
  obtain ⟨hc₂,hf₂⟩ := hg (-1) (by norm_num) 0 (by norm_num)
  have hu := mul_le_mul_of_nonneg_left (show (c 1 0 + c (-1) 0)/2 ≤ B by linarith)
    (show 0 ≤ 8*e^4 by positivity)
  linarith only [hh,hf₁,hf₂,hu,sq_nonneg e]

theorem expected_upper_growing {e B : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (hB : 0 < B) :
    expectedGain B e / e ≤ 2 + 8*B*e^3 := by
  rw [div_le_iff₀ he.1]
  have h : expectedGain B e ≤ 2*e + 8*B*e^4 :=
    csSup_le ⟨_,trial_achieves he hB 0⟩ (expected_long_prior ⟨he.1.le,he.2.le⟩)
  exact h.trans_eq (by ring)

/-- The growing-budget part of Theorem 2 for the expected-work model. -/
theorem expected_growing {ι : Type*} {l : Filter ι} {B e : ι → ℝ}
    (hB : Tendsto B l atTop) (he : Tendsto e l (𝓝[>] 0))
    (hsmall : Tendsto (fun i => B i * (e i)^3) l (𝓝 0)) :
    Tendsto (fun i => expectedGain (B i) (e i) / e i) l (𝓝 2) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [expected_lower_growing hB he (show 0 < (2-x)/2 by linarith)] with i hi
    linarith only [hi,hx]
  · intro x hx
    have hh := (hsmall.const_mul 8).const_add 2
    rw [mul_zero,add_zero] at hh
    obtain ⟨he',he₀⟩ := tendsto_nhdsWithin_iff.mp he
    filter_upwards [he₀,he'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      hB.eventually (eventually_gt_atTop 0),hh.eventually (gt_mem_nhds hx)]
      with i (h₀ : 0 < e i) h₁ h₂ h₃
    rw [← mul_assoc] at h₃
    exact (expected_upper_growing ⟨h₀,h₁⟩ h₂).trans_lt h₃

end ThresholdHC.SharpConstants.Sparse
end
