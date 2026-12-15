import ThresholdHC.SharpConstants.SparseScan
import ThresholdHC.SharpConstants.SparseScreen

/-!
# Independent randomized trial count with exact expected work

Randomizing between adjacent integer counts also implements a single
trial with probability r for r below one. This handles both regimes
with the same tree. The score per success is min(1, cost / budget).
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private theorem round_loss (j r α μ v t : ℝ) (hr : 0 ≤ r) :
    (r-j)*((0-t + (j+1)*α*μ)^2 + (j+1)*α^2*(v-μ^2)) +
      (1-(r-j))*((0-t + j*α*μ)^2 + j*α^2*(v-μ^2)) ≤
    (t-r*α*μ)^2 + r*α^2*v + (α*μ)^2 := by
  have h : (r-j)*(1-(r-j)) ≤ 1 := by nlinarith [sq_nonneg (r-j-1/2)]
  have he := mul_le_mul_of_nonneg_right h (sq_nonneg (α*μ))
  have hj : 0 ≤ r → 0 ≤ r*(α*μ)^2 := fun h => mul_nonneg h (sq_nonneg _)
  linarith only [he,hj hr]

private theorem trial_round {e B : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (hB : 0 < B)
    (n : ℕ) (α : ℝ) :
    let r := B/trialWork e n
    ∃ f, Trial e [] (fun _ _ => B) f ∧ ∀ a b,
      f a b ≤ (target e a b-r*α*trialMean e a b n)^2 +
        r*α^2*trialSecond e n + (α*trialMean e a b n)^2 := by
  intro r
  have hc := trialWork_pos he n
  have hr : 0 < r := div_pos hB hc
  let j := ⌊r⌋₊
  have hl : (j:ℝ) ≤ r := Nat.floor_le hr.le
  have hu : r < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  have ht := Trial.mix (r-j) (show r-j ∈ Icc (0:ℝ) 1 from
    ⟨sub_nonneg.mpr hl,by linarith⟩) (trial_block e n (j+1) α 0 []) (trial_block e n j α 0 [])
  simp only [likelihood,List.map_nil,List.prod_nil,one_mul,Nat.cast_succ] at ht
  have hw : (r-j)*((j+1:ℝ)*trialWork e n) + (1-(r-j))*(j*trialWork e n) = B := by
    calc
      _ = r*trialWork e n := by ring
      _ = B := div_mul_cancel₀ _ hc.ne'
  rw [hw] at ht
  refine ⟨_,ht,fun a b => ?_⟩
  exact round_loss j r α _ _ _ hr.le

private theorem scaled_mean_error {e μ V α η a b : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hm : |μ - e*b| ≤ V-e) (hv : |μ| ≤ V)
    (hα : α ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) 1) :
    (target e a b-η*μ)^2 ≤ (1-η*e+(V-e))^2 ∧ (α*μ)^2 ≤ V^2 := by
  have h1 : 0 ≤ 1-e := by linarith [he.2]
  have h2 : 0 ≤ e-η*e := sub_nonneg.mpr (mul_le_of_le_one_left he.1.le hη.2)
  have hc : |(1-e)*a| ≤ 1-e := by
    rw [abs_mul,abs_of_nonneg h1]
    exact mul_le_of_le_one_right h1 (abs_le.mpr ha)
  have hd : |(e-η*e)*b| ≤ e-η*e := by
    rw [abs_mul,abs_of_nonneg h2]
    exact mul_le_of_le_one_right h2 (abs_le.mpr hb)
  have hε : |η*(μ-e*b)| ≤ V-e := by
    rw [abs_mul,abs_of_nonneg hη.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hη.2).trans hm
  constructor
  · apply sq_le_sq.mpr
    rw [show target e a b-η*μ = (1-e)*a + (e-η*e)*b - η*(μ-e*b) by unfold target;ring]
    apply le_trans (abs_sub _ _)
    apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
    exact le_trans (by linarith only [hc,hd,hε]) (le_abs_self _)
  · apply sq_le_sq.mpr
    rw [abs_mul,abs_of_nonneg hα.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans (hv.trans (le_abs_self _))

/-- The conservative gain certificate in terms of normalized second
moment v and the work-to-budget ratio w. -/
def trialCertificate (e v w : ℝ) :=
  let α := min 1 w
  let η := 1 / max 1 w
  2*(η-(v-1)) - e*(η-(v-1))^2 - η*α*v - e*v^2

theorem trial_achieves {e B : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (hB : 0 < B) (n : ℕ) :
    e * trialCertificate e (trialSecond e n/e) (trialWork e n/B) ∈ expectedImprovements B e := by
  let w := trialWork e n/B
  let α := min 1 w
  let η := 1 / max 1 w
  let r := B/trialWork e n
  have hc := trialWork_pos he n
  have hw : 0 < w := div_pos hc hB
  have hα : α ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one hw.le,min_le_left _ _⟩
  have hη : η ∈ Icc (0:ℝ) 1 := ⟨by unfold η; positivity,
    div_le_one_of_le₀ (le_max_left _ _) (by positivity)⟩
  have hr : r*α = η := by
    unfold r α η
    rcases le_total 1 w with h|h
    · rw [min_eq_left h,max_eq_right h]
      unfold w
      field_simp
    · rw [min_eq_right h,max_eq_left h]
      unfold w
      field_simp
  obtain ⟨f,ht,hf⟩ := trial_round he hB n α
  refine ⟨_,f,ht,fun a ha b hb => ⟨le_rfl,?_⟩⟩
  have hm := trialMean_bound he ha hb n
  have hu := scaled_mean_error he ha hb hm.1 hm.2 hα hη
  specialize hf a b
  rw [hr, sq α,← mul_assoc r,hr] at hf
  have he0 := he.1
  have hcert : e * trialCertificate e (trialSecond e n/e) w =
      1 - ((1-η*e+(trialSecond e n-e))^2 + η*α*trialSecond e n + (trialSecond e n)^2) := by
    unfold trialCertificate η α
    field_simp
    ring
  exact hcert.le.trans (sub_le_sub_left (hf.trans (add_le_add
    (add_le_add_left hu.1 _) hu.2)) _)

theorem expectedGain_trial {e B : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (hB : 0 < B) (n : ℕ) :
    trialCertificate e (trialSecond e n/e) (trialWork e n/B) ≤ expectedGain B e / e := by
  rw [le_div_iff₀ he.1,mul_comm]
  exact le_csSup (expectedImprovements_bddAbove B he) (trial_achieves he hB n)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Achievable gain with fixed and diverging mean budgets

The budget may depend on the rarity parameter in the second theorem.
The construction is feasible for every positive budget and imposes no
joint scaling restriction for these one-sided bounds.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter
open scoped Topology

private theorem certificate_limit {ι : Type*} {l : Filter ι} {e w : ι → ℝ} {w₀ : ℝ}
    (he : Tendsto e l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => trialCertificate (e i) (trialSecond (e i) (trialDepth (e i))/e i) (w i))
      l (𝓝 (trialCertificate 0 1 w₀)) := by
  have he' := tendsto_nhdsWithin_iff.mp he |>.1
  have hv := trialLimits.2.comp he
  have ha := (tendsto_const_nhds (x := (1:ℝ))).min hw
  have hη := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).max hw) (by positivity)
  have hc := hη.sub (hv.sub_const 1)
  exact ((((hc.const_mul 2).sub (he'.mul (hc.pow 2))).sub
    ((hη.mul ha).mul hv)).sub (he'.mul (hv.pow 2)))

private theorem certificate_value {B : ℝ} (hB : 0 < B) :
    trialCertificate 0 1 (3/B) = budgetGain B := by
  unfold trialCertificate budgetGain
  by_cases h : B ≤ 3
  · have h' : 1 ≤ 3/B := (le_div_iff₀ hB).mpr (by simpa)
    rw [min_eq_left h',max_eq_right h',ite_eq_left h]
    field_simp
    ring
  · have h' : 3/B ≤ 1 := (div_le_iff₀ hB).mpr (by linarith)
    rw [min_eq_right h',max_eq_left h',ite_eq_right h]
    ring

theorem expected_lower {B : ℝ} (hB : 0 < B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), budgetGain B - δ ≤ expectedGain B e / e := by
  have ht := certificate_limit (e := fun e => e) tendsto_id (trialLimits.1.div_const B)
  rw [certificate_value hB] at ht
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hd)),self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with e h (he : 0 < e) hu
  exact h.le.trans (expectedGain_trial ⟨he,hu⟩ hB _)

theorem expected_lower_growing {ι : Type*} {l : Filter ι} {B e : ι → ℝ}
    (hB : Tendsto B l atTop) (he : Tendsto e l (𝓝[>] 0)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in l, 2-δ ≤ expectedGain (B i) (e i) / e i := by
  have hw : Tendsto (fun i => trialWork (e i) (trialDepth (e i)) / B i) l (𝓝 0) :=
    (trialLimits.1.comp he).div_atTop hB
  have ht := certificate_limit he hw
  rw [show trialCertificate 0 1 0 = 2 by norm_num [trialCertificate]] at ht
  have hg : ∀ᶠ i in l, e i ∈ Set.Ioo (0:ℝ) (1/2) := by
    obtain ⟨he',he₀⟩ := tendsto_nhdsWithin_iff.mp he
    exact he₀.and (he'.eventually (gt_mem_nhds (by norm_num)))
  filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self _ hd)),hg,
    hB.eventually (eventually_gt_atTop 0)] with i hi h hB'
  exact hi.le.trans (expectedGain_trial h hB' _)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Sharp hard-cap gain beyond the transition

The two-stage search uses a fixed number j of fixed-length screens, plus
a long verification on the first successful label. Sending the screen
length to infinity and then j to infinity gives the sharp constant.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

private theorem choose_screen {c : ℝ} (hc : c < 2) :
    ∃ j k : ℕ, 0 < j ∧ trialSecond 0 k ∈ Ioo (0:ℝ) 1 ∧
      c < (2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)*attempts (trialSecond 0 k) j := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((2-c)⁻¹)
  have hc' : 0 < 2-c := sub_pos.mpr hc
  have hj' : 0 < (j:ℝ) := lt_trans (by positivity) hj
  have hj₀ : 0 < j := by exact_mod_cast hj'
  have hu : c < (2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)*attempts 0 j := by
    have hr : (j:ℝ)⁻¹ < 2-c := by
      simpa using one_div_lt_one_div_of_lt (by positivity) hj
    rw [attempts_zero, show (2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)*j = 2-(j:ℝ)⁻¹ by
      field_simp]
    linarith
  have h : Tendsto (trialSecond 0) atTop (𝓝 0) := by
    have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    change Tendsto (fun k => trialSecond 0 k) atTop (𝓝 0)
    simpa only [trialSecond, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,zero_add,one_mul, pow_succ _ (_ : ℕ), zero_mul] using (h₀.mul_const (1/2)).add (h₀.mul_const (1/2))
  have hk := ((attempts_limit h j).const_mul
    (2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)).eventually (lt_mem_nhds hu)
  obtain ⟨k,hk₁,hk₂⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and hk).exists
  refine ⟨j,k,hj₀,⟨?_,hk₁⟩,hk₂⟩
  simp only [trialSecond, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,zero_add,one_mul]
  positivity

theorem trialSecond_limit {ι : Type*} {l : Filter ι} {e : ι → ℝ}
    (he : Tendsto e l (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => trialSecond (e i) k) l (𝓝 (trialSecond 0 k)) := by
  unfold trialSecond
  exact he.add ((he.const_sub _).mul
    ((((he.pow 2).const_add _).pow _).add (((he.pow 2).const_sub _).pow _)))

private theorem verification_limit {ι : Type*} {l : Filter ι} {e : ι → ℝ}
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (n : ι → ℕ) (hn : Tendsto (fun i => e i * 2^n i) l atTop) :
    Tendsto (fun i => (trialSecond (e i) (n i) - e i) / e i) l (𝓝 0) := by
  have hu := (large_unanimity n e he₀ he hn).const_mul 2
  rw [mul_zero] at hu
  have h (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) (m : ℕ) :
      0 ≤ trialSecond x m - x ∧ trialSecond x m - x ≤ 2*(1/2+x^2)^m := by
    have h₁ : 0 ≤ 1-x := by linarith
    have h₂ : 0 ≤ 1/2-x^2 := by nlinarith
    rw [trialSecond, add_sub_cancel_left]
    constructor
    · positivity
    · refine (mul_le_of_le_one_left (by positivity) (show 1-x ≤ 1 by linarith)).trans ?_
      have hs := pow_le_pow_left₀ h₂ (show 1/2-x^2 ≤ 1/2+x^2 by linarith [sq_nonneg x]) (m+1)
      have ht := pow_le_pow_of_le_one (show 0 ≤ 1/2+x^2 by positivity)
        (show 1/2+x^2 ≤ 1 by linarith) (Nat.le_succ m)
      rw [Nat.succ_eq_add_one] at ht
      linarith only [hs,ht]
  have h' := he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [he₀,h'] with i hi hi' using div_nonneg (h _ hi hi' _).1 hi.le
  · filter_upwards [he₀,h'] with i hi hi'
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _ hi hi' _).2 hi.le

private theorem reserve_flips {ι : Type*} {l : Filter ι} {e : ι → ℝ}
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (m : ι → ℕ) (hm : Tendsto (fun i => e i * 2^m i) l atTop) (r k : ℕ) :
    (∀ᶠ i in l, r ≤ m i) ∧ Tendsto (fun i => e i * 2^(k+(m i-r))) l atTop := by
  have hr : ∀ᶠ i in l, r ≤ m i := by
    filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
      hm.eventually (eventually_ge_atTop ((2:ℝ)^r))] with i hi hi'
    by_contra! h
    exact (not_lt.mpr hi') (lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hi.le)
      (pow_lt_pow_right₀ (by norm_num) h))
  refine ⟨hr, tendsto_atTop_mono' l ?_ (hm.atTop_div_const (show 0 < (2:ℝ)^r by positivity))⟩
  filter_upwards [hr,he₀] with i h hi
  rw [div_le_iff₀ (by positivity),mul_assoc, ← pow_add,
    show k+(m i-r)+r = k+m i by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hi.le


/-- For caps exceeding log₂(1/e) by a diverging additive amount, the
screening strategy guarantees any improvement coefficient below two. -/
theorem long_achievable {ι : Type*} {l : Filter ι} (m : ι → ℕ) (e : ι → ℝ)
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (hm : Tendsto (fun i => e i * 2^m i) l atTop) {c : ℝ} (hc : c < 2) :
    ∀ᶠ i in l, ∃ g ∈ improvements (m i) (e i), c < g / e i := by
  obtain ⟨j,k,hj,hk,hc'⟩ := choose_screen hc
  let n (i : ι) := m i - j*(k+1)
  obtain ⟨hr,ht⟩ := reserve_flips he₀ he m hm (j*(k+1)) k
  have hv := verification_limit he₀ he (fun i => k+n i) ht
  have hs := trialSecond_limit he k
  have hl := (((attempts_limit hs j).const_mul
    (2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)).sub he).sub (hv.const_mul 3)
  rw [sub_zero,mul_zero,sub_zero] at hl
  filter_upwards [hr,he₀,he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hs.eventually (Ioo_mem_nhds hk.1 hk.2),hl.eventually (lt_mem_nhds hc')]
    with i hi h₀ h₁ h₂ h₃
  have hn : n i + j*(k+1) ≤ m i := by unfold n; omega
  refine ⟨_,scan_achievable ⟨h₀,h₁⟩ hn hj (Ioo_subset_Icc_self h₂), ?_⟩
  apply lt_of_lt_of_eq h₃
  field_simp

/-- Long-cap assertion of Theorem 1 for arbitrary budgets with e³ m → 0. -/
theorem growing_long_cap {ι : Type*} {l : Filter ι} (m : ι → ℕ) (e : ι → ℝ)
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (hm : Tendsto (fun i => e i * 2^m i) l atTop)
    (hs : Tendsto (fun i => (m i:ℝ)*(e i)^3) l (𝓝 0)) :
    Tendsto (fun i => hardGain (m i) (e i) / e i) l (𝓝 2) := by
  have h := he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [long_achievable m e he₀ he hm hc,he₀,h] with i hi h₀ h₁
    obtain ⟨g,hg,hg'⟩ := hi
    have hu := long_prior (m i) (e := e i) ⟨h₀.le,h₁.le⟩
    exact hg'.trans_le (div_le_div_of_nonneg_right (le_csSup ⟨_,hu⟩ hg) h₀.le)
  · intro c hc
    have hu := (hs.const_mul 8).const_add 2
    rw [mul_zero,add_zero] at hu
    filter_upwards [long_achievable m e he₀ he hm (by norm_num : (0:ℝ) < 2),he₀,h,
      hu.eventually (gt_mem_nhds hc)] with i hi h₀ h₁ hi'
    obtain ⟨g,hg,-⟩ := hi
    have hr := csSup_le ⟨_,hg⟩ (long_prior (m i) (e := e i) ⟨h₀.le,h₁.le⟩)
    rw [div_lt_iff₀ h₀, hardGain]
    linarith only [hr,mul_lt_mul_of_pos_right hi' h₀]

end ThresholdHC.SharpConstants.Sparse
end
