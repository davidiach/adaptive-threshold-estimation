import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ThresholdHC.SharpConstants.CriticalLower
import ThresholdHC.SharpConstants.HeatRealization
import ThresholdHC.SharpConstants.Modulus
import ThresholdHC.SharpConstants.PosteriorBounds
import ThresholdHC.SharpConstants.UniformPosterior

/-!
# Compact drift comparison for a regularly varying gap distribution

A fixed finite grid in the rescaled drift variable suffices. The mass
between successive endpoints is given by the difference of the two CDF
values. Using half-open cells makes the proof valid also for atomic laws.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace ThresholdHC.SharpConstants
open ThresholdHC.Tier6 (Gap)

private theorem drift_zero_empty : {d : Gap | 2 * d.val ≤ 0} = ∅ := by
  ext d
  simp only [mem_ofPred_eq, notMem_empty, iff_false]
  exact not_le_of_gt (mul_pos (by norm_num) d.property.1)

private theorem drift_cdf_limit (μ : Measure Gap)
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a))
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => μ.real {d : Gap | 2 * d.val ≤ x / Real.sqrt n} /
      gapCDF μ (1 / (2 * Real.sqrt n))) atTop (𝓝 x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [drift_zero_empty]
  have h : Tendsto (fun n : ℕ => 1 / (2 * Real.sqrt n)) atTop (𝓝[>] 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  refine ((hreg x hx).comp h).congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, gapCDF]
  congr 2
  ext d
  simp only [mem_ofPred_eq]
  rw [show x * (1 / (2 * Real.sqrt n)) = x / Real.sqrt n / 2 by ring,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm d.val]

private theorem drift_grid_mass (μ : Measure Gap)
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a))
    {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range K,
      |μ.real {d : Gap | 2 * d.val ≤ (↑(i+1 : ℕ) * δ) / Real.sqrt n} /
          gapCDF μ (1 / (2 * Real.sqrt n)) -
       μ.real {d : Gap | 2 * d.val ≤ (↑i * δ) / Real.sqrt n} /
          gapCDF μ (1 / (2 * Real.sqrt n)) - δ| ≤ δ^2 := by
  refine (eventually_all_finset _).mpr fun i _ => ?_
  have h := (drift_cdf_limit μ hreg (x := ↑(i+1 : ℕ) * δ) (by positivity)).sub
    (drift_cdf_limit μ hreg (x := ↑i * δ) (by positivity))
  rw [show ↑(i+1 : ℕ) * δ - ↑i * δ = δ by push_cast; ring] at h
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ (pow_pos hδ 2))] with n hn
  rw [Real.dist_eq] at hn
  exact hn.le

private theorem drift_cell_algebra {p t δ C X y I : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hδ : 0 < δ) (h₁ : δ ≤ 1) (hC : 0 < C)
    (hmass : |X/p - δ| ≤ δ^2) (hy : |y| ≤ C*t)
    (hI : δ/t * (y - C*t*δ) ≤ I) :
    X * (y + C*t*δ) ≤ t*p * (I + 4*C*δ^2) := by
  have hX : |X - δ*p| ≤ δ^2*p := by
    calc
      |X - δ*p| = |(X/p - δ)*p| := by rw [sub_mul, div_mul_cancel₀ _ hp.ne']
      _ ≤ _ := by rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_right hmass hp.le
  have hY : |y + C*t*δ| ≤ 2*C*t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by positivity : 0 < C*t*δ)]
    linarith only [hy, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C*t)]
  have he := (le_abs_self ((X - δ*p)*(y + C*t*δ))).trans (by
    rw [abs_mul]
    exact mul_le_mul hX hY (abs_nonneg _) (by positivity) :
      |(X - δ*p)*(y + C*t*δ)| ≤ δ^2*p * (2*C*t))
  have hi : p*δ * (y - C*t*δ) ≤ t*p*I := by
    convert mul_le_mul_of_nonneg_left hI (mul_pos ht hp).le using 1
    field_simp
  linarith only [he, hi]

private theorem drift_cell (μ : Measure Gap) [IsProbabilityMeasure μ]
    {p t δ C a b : ℝ} (hp : 0 < p) (ht : 0 < t) (hδ : 0 < δ)
    (h₁ : δ ≤ 1) (hC : 0 < C) (hba : b-a = δ/t)
    (hmass : |μ.real {d : Gap | 2*d.val ≤ b}/p - μ.real {d : Gap | 2*d.val ≤ a}/p - δ|
      ≤ δ^2)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hi : Integrable (fun d : Gap => g (2*d.val)) μ)
    (hg' : ∀ x ∈ Icc a b, |g x| ≤ C*t ∧ |deriv g x| ≤ C*t^2) :
    (∫ d : Gap in {d | 2*d.val ≤ b}, g (2*d.val) ∂μ) ≤
      (∫ d : Gap in {d | 2*d.val ≤ a}, g (2*d.val) ∂μ) +
        t*p * ((∫ x in a..b, g x) + 4*C*δ^2) := by
  have hab : a ≤ b := sub_nonneg.mp (hba.symm ▸ div_nonneg hδ.le ht.le)
  have osc (x : ℝ) (hx : x ∈ Icc a b) : |g x - g a| ≤ C*t*δ := by
    rcases hx.1.eq_or_lt with heq | hax
    · rw [heq, sub_self, abs_zero]; positivity
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope g hax hg.continuous.continuousOn
      hg.differentiableOn
    have hh := (hg' z ⟨hz.1.le, hz.2.le.trans hx.2⟩).2
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hax)] at hh
    calc
      _ ≤ C*t^2 * (x-a) := (div_le_iff₀ (sub_pos.mpr hax)).mp hh
      _ ≤ C*t^2 * (b-a) := by gcongr; exact hx.2
      _ = C*t*δ := by rw [hba]; field_simp
  have hI : δ/t * (g a - C*t*δ) ≤ ∫ x in a..b, g x := by
    have hl := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := g a - C*t*δ))
      (hg.continuous.intervalIntegrable a b) (fun x hx => by
        linarith only [(abs_le.mp (osc x hx)).1])
    rwa [intervalIntegral.integral_const, smul_eq_mul, hba] at hl
  let S := fun x : ℝ => {d : Gap | 2*d.val ≤ x}
  have hm (x : ℝ) : MeasurableSet (S x) := measurableSet_le (by fun_prop) measurable_const
  have hsub : S a ⊆ S b := fun _ h => le_trans h hab
  have hmass' : |μ.real (S b \ S a) / p - δ| ≤ δ^2 := by
    rw [measureReal_sdiff hsub (hm a), sub_div]
    exact hmass
  have hsplit := setIntegral_union (s := S b \ S a) disjoint_sdiff_left (hm a)
    hi.integrableOn hi.integrableOn
  rw [sdiff_union_of_subset hsub, add_comm] at hsplit
  change (∫ d in S b, g (2*d.val) ∂μ) ≤ (∫ d in S a, g (2*d.val) ∂μ) + _
  rw [hsplit]
  refine add_le_add_right ?_ _
  have hupper := setIntegral_mono_on hi.integrableOn
    (integrable_const (g a + C*t*δ)).integrableOn ((hm b).diff (hm a))
    (fun d hd => by
      have hx : 2*d.val ∈ Icc a b := ⟨(not_le.mp hd.2).le, hd.1⟩
      linarith only [(abs_le.mp (osc _ hx)).2])
  rw [setIntegral_const, smul_eq_mul] at hupper
  exact hupper.trans (drift_cell_algebra hp ht hδ h₁ hC hmass' (hg' a ⟨le_rfl, hab⟩).1 hI)

/-- Uniform compact comparison after scaling drift by the square root of the depth.
The depth beyond which this holds is independent of the test function. -/
theorem posterior_cdf_comparison (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a))
    {M C ε : ℝ} (hM : 1 ≤ M) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℝ → ℝ, Differentiable ℝ g →
      (∀ x ∈ Icc 0 (M / Real.sqrt n), |g x| ≤ C * Real.sqrt n ∧ |deriv g x| ≤ C * n) →
      (∫ d : Gap in {d | 2*d.val ≤ M / Real.sqrt n}, g (2*d.val) ∂μ) ≤
        Real.sqrt n * gapCDF μ (1 / (2 * Real.sqrt n)) *
          ((∫ x in (0 : ℝ)..M / Real.sqrt n, g x) + ε) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max M (4*C*M^2/ε))
  obtain ⟨hK₁, hK₂⟩ := max_lt_iff.mp hK
  have hM₀ : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hK₀ : (0 : ℝ) < K := hM₀.trans hK₁
  let δ := M / (K : ℝ)
  have hδ : 0 < δ := div_pos hM₀ hK₀
  have h₁ : δ ≤ 1 := (div_le_one hK₀).mpr hK₁.le
  have hgrid : (K : ℝ) * δ = M := mul_div_cancel₀ _ hK₀.ne'
  have herr : (K : ℝ) * (4*C*δ^2) ≤ ε := by
    calc
      _ = 4*C*M^2/(K : ℝ) := by unfold δ; field_simp
      _ ≤ _ := (div_le_iff₀ hK₀).mpr (by linarith only [(div_lt_iff₀ hε).mp hK₂])
  filter_upwards [eventually_gt_atTop 0, drift_grid_mass μ hreg hδ K] with n hn hm
  intro g hg hg'
  have hi : Integrable (fun d : Gap => g (2*d.val)) μ := by
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    refine (integrable_const D).mono' (hg.continuous.measurable.comp
      (show Measurable (fun d : Gap => 2*d.val) by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun d => hD _ ⟨?_, ?_⟩)
    · linarith only [d.property.1]
    · linarith only [d.property.2]
  let t := Real.sqrt n
  let p := gapCDF μ (1 / (2*t))
  have ht : 0 < t := by unfold t; positivity
  have hp : 0 < p := hpos _ (by positivity)
  have hsum (i : ℕ) (hiK : i ≤ K) :
      (∫ d : Gap in {d | 2*d.val ≤ ↑i*δ/t}, g (2*d.val) ∂μ) ≤
        t*p * ((∫ x in (0 : ℝ)..↑i*δ/t, g x) + ↑i * (4*C*δ^2)) := by
    induction i with
    | zero => simp [drift_zero_empty]
    | succ i ih =>
      let a := (i : ℝ)*δ/t
      let b := ↑(i+1 : ℕ)*δ/t
      have ha : 0 ≤ a := by unfold a; positivity
      have hb : b ≤ M/t := by
        unfold b
        rw [← hgrid]
        gcongr
      have hba : b-a = δ/t := by unfold a b; push_cast; ring
      have step := drift_cell μ hp ht hδ h₁ hC hba (hm i (Finset.mem_range.mpr hiK))
        hg hi (fun x hx => by
          rw [show t^2 = (n : ℝ) from Real.sq_sqrt (by positivity)]
          exact hg' x ⟨ha.trans hx.1, hx.2.trans hb⟩)
      refine step.trans ((add_le_add_left (ih (Nat.le_of_succ_le hiK)) _).trans ?_)
      change t*p * ((∫ x in (0 : ℝ)..a, g x) + ↑i * (4*C*δ^2)) +
        t*p * ((∫ x in a..b, g x) + 4*C*δ^2) ≤
          t*p * ((∫ x in (0 : ℝ)..b, g x) + ↑(i+1 : ℕ) * (4*C*δ^2))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.continuous.intervalIntegrable 0 a) (hg.continuous.intervalIntegrable a b)]
      push_cast
      exact le_of_eq (by ring)
  have h := hsum K le_rfl
  rw [hgrid] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right herr _) (mul_pos ht hp).le)

end ThresholdHC.SharpConstants
end

/-!
For fixed depth the ordered word probabilities are log-convex in the
head count. A quadratic form proves the inequality even for null words.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)
variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem positive_wordProb (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (n k : ℕ) (_hk : k ≤ n) : 0 < wordProb μ n k := by
  apply (integral_pos_iff_support_of_nonneg (wordMass_nonneg n k)
    (integrable_wordMass μ n k)).mpr
  have hp : 0 < μ {d : Gap | d.val ≤ 1/4} := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_pos.mpr (hpos _ (by norm_num))
  apply hp.trans_le (measure_mono ?_)
  intro d hd
  change d.val ≤ 1/4 at hd
  have ha : 0 < 1/2 + d.val := by linarith [d.property.1]
  have hb : 0 < 1/2 - d.val := by linarith
  apply ne_of_gt
  unfold wordMass
  positivity

theorem wordProb_mono_step (n k : ℕ) (hk : k < n) (h : n-k ≤ k) :
    wordProb μ n k ≤ wordProb μ n (k+1) := by
  apply integral_mono (integrable_wordMass μ n k) (integrable_wordMass μ n (k+1))
  intro d
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hc := word_children m k (by omega) d
  rw [hc.1,hc.2.1]
  have hs := wordSigned_nonneg m k (by omega) d
  linarith only [mul_nonneg d.property.1.le hs]

private theorem wordMass_quadratic (n k : ℕ) (hk : k+1 < n) (t : ℝ) (d : Gap) :
    0 ≤ wordMass n k d * (t * t) + wordMass n (k+1) d * (-2*t) +
      wordMass n (k+2) d := by
  let a := 1/2 + d.val
  let b := 1/2 - d.val
  have ha : 0 ≤ a := by unfold a; linarith [d.property.1]
  have hb : 0 ≤ b := by unfold b; linarith [d.property.2]
  let m := n-(k+2)
  have h₀ : n-k = m+2 := by omega
  have h₁ : n-(k+1) = m+1 := by omega
  calc
    _ ≤ (a^k*b^m*(b*t-a)^2 + b^k*a^m*(a*t-b)^2)/2 := by positivity
    _ = _ := by
      simp only [wordMass,h₀,h₁,pow_add,pow_one]
      unfold a b m
      ring

theorem wordProb_log_convex (n k : ℕ) (hk : k+1 < n) :
    wordProb μ n (k+1)^2 ≤ wordProb μ n k * wordProb μ n (k+2) := by
  have h (t : ℝ) : 0 ≤ wordProb μ n k * (t * t) + (-2 * wordProb μ n (k+1)) * t +
      wordProb μ n (k+2) := by
    rw [mul_comm (-2),mul_assoc (wordProb μ n (k+1))]
    unfold wordProb
    rw [← integral_mul_const, ← integral_mul_const]
    have hi := (integrable_wordMass μ n k).mul_const (t*t)
    have hj := (integrable_wordMass μ n (k+1)).mul_const (-2*t)
    have hs : Integrable (fun d => wordMass n k d * (t*t) +
      wordMass n (k+1) d * (-2*t)) μ := hi.add hj
    rw [← integral_add hi hj, ← integral_add hs (integrable_wordMass μ n (k+2))]
    exact integral_nonneg (wordMass_quadratic n k hk t)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

end ThresholdHC.SharpConstants
end

/-!
# From a central word probability estimate to the all-word posterior bound

Replacing a tail by a head gives an exact recursion for the signed
reciprocal-drift integral. In the central window we compare this recursion
to its uniform version. Beyond the window log-convexity of word probabilities
keeps the contraction at least as strong as at the edge of the window.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)
local notation "υ" => ((2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume)
attribute [local instance] uniform_gap_probability

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem central_word (n k : ℕ) (h : n-k ≤ k) (hc : k ≤ n-k+1)
    (hp : 0 < wordProb μ n k) :
    fullPosterior μ n k = (k:ℝ) - (n-k : ℕ) := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · simp [fullPosterior,wordSigned,e,mul_comm]
  · have he : k = n-k+1 := by omega
    have H (d : Gap) : wordSigned n k d * (1 / (2*d.val)) = wordMass n k d := by
      have hd := d.property.1
      unfold wordSigned wordMass
      rw [show (1/2+d.val)^k = (1/2+d.val)^(n-k) * (1/2+d.val) by
           rw [←pow_succ,←he],
        show (1/2-d.val)^k = (1/2-d.val)^(n-k) * (1/2-d.val) by
           rw [←pow_succ,←he]]
      field_simp
      ring
    rw [fullPosterior]
    simp_rw [H]
    rw [show (∫ d, wordMass n k d ∂μ) = wordProb μ n k by rfl, div_self hp.ne']
    have hv : (k:ℝ) = ((n-k:ℕ):ℝ)+1 := by exact_mod_cast he
    linarith

private def prevRatio (n k : ℕ) := wordProb μ n k / wordProb μ n (k+1)

private theorem full_step (n k : ℕ) (hk : k < n)
    (hp : 0 < wordProb μ n k) (hq : 0 < wordProb μ n (k+1)) :
    fullPosterior μ n (k+1) = 1 + prevRatio μ n k * (fullPosterior μ n k + 1) := by
  have eqn (j : ℕ) (hj : 0 < wordProb μ n j) : wordProb μ n j * fullPosterior μ n j =
      ∫ d, wordSigned n j d * (1/(2*d.val)) ∂μ := by
    rw [fullPosterior, mul_div_cancel₀ _ hj.ne']
  have h : wordProb μ n (k+1) * fullPosterior μ n (k+1) -
      wordProb μ n k * fullPosterior μ n k = wordProb μ n (k+1) + wordProb μ n k := by
    rw [eqn _ hq,eqn _ hp,← integral_sub (integrable_fullPosterior μ n _ hk)
        (integrable_fullPosterior μ n _ hk.le),
      wordProb, wordProb, ← integral_add (integrable_wordMass μ _ _) (integrable_wordMass μ _ _)]
    exact integral_congr_ae (ae_of_all _ (signed_difference n k hk))
  unfold prevRatio
  field_simp
  linarith only [h]

private theorem compare_step {b t d s r x y z : ℝ}
    (ht : 1 ≤ t) (hd : 0 < d) (hs : 0 ≤ s)
    (hb : 0 < b) (hbn : t^2 ≤ 2*b)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : b*r - (t^2+1-b) ≤ d*t)
    (hx : x ≤ y+3*d*s) (hy : 0 ≤ y) (hy' : y ≤ 2*t)
    (hz : b*z = (t^2+1-b)*y + (t^2+1)) :
    1 + r*(x+1) ≤ z + 3*d*(s+2) := by
  have hrx : r*(x+1) ≤ r*(y+1) + 3*d*s := by
    linarith only [mul_le_mul_of_nonneg_left hx hr,
      mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ 3*d*s)]
  have he : (b*r-(t^2+1-b))*(y+1) ≤ 6*d*b := calc
    _ ≤ d*t*(y+1) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ d*t*(3*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hbn hd.le]
  apply le_of_mul_le_mul_left _ hb
  linarith only [hz,he,mul_le_mul_of_nonneg_left hrx hb.le]

variable {n : ℕ} (ht : 10 ≤ √n)
  (hp : ∀ j ≤ n, 0 < wordProb μ n j)
  (hr : ∀ j < n, n-j ≤ j → prevRatio μ n j ≤ 1)
  (hlog : ∀ j, j+1 < n → prevRatio μ n (j+1) ≤ prevRatio μ n j)
  {d : ℝ} (hd : 0 < d)
  (hm : ∀ k < n, n-k ≤ k → 2*(k:ℝ)-n ≤ 4*√n →
    ((k:ℝ)+1)*prevRatio μ n k - ((n:ℝ)-k) ≤ d*√n)

include hp ht hr hd hm in
private theorem compare_central
    (hu : ∀ j ≤ n, n-j ≤ j → fullPosterior υ n j ≤ 2*√n)
    (k : ℕ) (hk : k ≤ n) (hs : n-k ≤ k) (hw : 2*(k:ℝ)-n ≤ 4*√n) :
    fullPosterior μ n k ≤ fullPosterior υ n k + 3*d*(2*(k:ℝ)-n) := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    norm_num [this] at ht
  | succ k ih =>
    have h : (0:ℝ) ≤ 2*(k+1)-n := by
      have e : n ≤ 2*(k+1) := by omega
      exact sub_nonneg.mpr (by exact_mod_cast e)
    push_cast at hw ⊢
    by_cases h₀ : n-k ≤ k
    · have h₁ : 2*(k:ℝ)-n ≤ 4*√n := by linarith
      have h₂ : (n:ℝ) ≤ 2*k := by exact_mod_cast (show n ≤ 2*k by omega)
      have hsqrt := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      have hmid := hm k hk h₀ h₁
      rw [full_step μ n k hk (hp k (by omega)) (hp _ hk),
        show 2*((k:ℝ)+1)-n = 2*k-n+2 by ring]
      refine compare_step (b := k+1) (t := √n) (by linarith) hd (by linarith) (by positivity)
        (by linarith) (div_nonneg (hp k (by omega)).le (hp _ hk).le) (hr _ hk h₀)
        ?_ (ih (by omega) h₀ h₁) (fullPosterior_nonneg υ n k (by omega) h₀)
        (hu _ (by omega) h₀) ?_
      · linarith only [hmid,hsqrt]
      · rw [hsqrt]
        linarith only [uniform_posterior_step υ uniform_gap_cdf (n := n) (k := k) hk]
    · rw [central_word μ n _ hs (by omega) (hp _ hk),
        central_word υ n _ hs (by omega) (uniform_wordProb_pos υ uniform_gap_cdf _ _)]
      exact le_add_of_nonneg_right (by positivity)

omit [IsProbabilityMeasure μ] in
include ht hm hlog in
private theorem edge_contraction (hd' : d ≤ 1/2) (k : ℕ) (hk : k < n)
    (hw : 4*√n - 2 ≤ 2*(k:ℝ)-n) :
    3 ≤ √n * (1 - prevRatio μ n k) := by
  induction k with
  | zero =>
    push_cast at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  | succ k ih =>
    push_cast at hw
    by_cases h : 2*((k:ℝ)+1)-n ≤ 4*√n
    · have hh : n ≤ 2*(k+1) := by
        exact_mod_cast (show (n:ℝ) ≤ 2*((k:ℝ)+1) by linarith)
      have hm' := hm (k+1) hk (by omega) (by push_cast;exact h)
      push_cast at hm'
      have hs : (k+1+1:ℝ) ≤ n := by exact_mod_cast hk
      have ht' : 0 < √n := by linarith
      have hi : 3*√n ≤ ((k:ℝ)+1+1)*(1-prevRatio μ n (k+1)) := by
        linarith only [hm',hw,ht,mul_le_mul_of_nonneg_right hd' ht'.le]
      have hpos : 0 ≤ 1-prevRatio μ n (k+1) :=
        nonneg_of_mul_nonneg_right (by linarith only [hi,ht]) (by positivity : 0 < (k+1+1:ℝ))
      have hh' := hi.trans (mul_le_mul_of_nonneg_right hs hpos)
      apply le_of_mul_le_mul_left _ ht'
      rw [← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _),mul_comm _ (3:ℝ)]
      exact hh'
    · have hc := ih (by omega) (by linarith)
      exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (hlog k hk) _) (by positivity))


private theorem hold_bound {r C t x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hc : 3 ≤ t * (1-r)) (hC : 2/3 ≤ C) (hx : x ≤ C*t) :
    1 + r*(x+1) ≤ C*t := by
  linarith only [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ C), hC, hr',
    mul_le_mul_of_nonneg_left hx hr]

include hp hr hlog ht hm hd in
private theorem full_envelope (hd' : d ≤ 1/24)
    (hu : ∀ j ≤ n, n-j ≤ j → fullPosterior υ n j ≤ (1/davisAlpha+12*d)*√n)
    (k : ℕ) (hk : k ≤ n) (hs : n-k ≤ k) :
    fullPosterior μ n k ≤ (1/davisAlpha+24*d)*√n := by
  have ha : 2/3 ≤ 1/davisAlpha := by
    rw [le_div_iff₀ davisAlpha_pos]
    linarith [davisAlpha_bounds.2]
  have ha' : 1/davisAlpha ≤ 1 := by
    rw [div_le_iff₀ davisAlpha_pos]
    linarith [davisAlpha_bounds.1]
  have hfree (j : ℕ) (hj : j ≤ n) (hj' : n-j ≤ j) :
      fullPosterior υ n j ≤ 2*√n :=
    (hu j hj hj').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  induction k with
  | zero =>
    have : n = 0 := by omega
    norm_num [this] at ht
  | succ k ih =>
    by_cases hw : 2*((k+1:ℕ):ℝ)-n ≤ 4*√n
    · have h := compare_central μ ht hp hr hd hm hfree (k+1) hk hs hw
      linarith only [h,hu _ hk hs,mul_le_mul_of_nonneg_left hw hd.le]
    · push_cast at hw
      have hh : n ≤ 2*k := by exact_mod_cast (show (n:ℝ) ≤ 2*k by linarith)
      have h₀ : n-k ≤ k := by omega
      rw [full_step μ n k hk (hp k (by omega)) (hp _ hk)]
      exact hold_bound (div_nonneg (hp k (by omega)).le (hp _ hk).le) (hr k hk h₀)
        (edge_contraction μ ht hlog hm (by linarith) k hk (by linarith))
        (by linarith) (ih (by omega) h₀)


/-- An estimate on the mass derivative only for central words suffices
for the posterior bound at every positive depth and every head count. -/
theorem posterior_of_moderate
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hmod : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < n → n-k ≤ k →
      2*(k:ℝ)-n ≤ 4*√n → ((k:ℝ)+1)*wordProb μ n k -
        ((n:ℝ)-k)*wordProb μ n (k+1) ≤ ε * √n * wordProb μ n k) :
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
      |wordPosterior μ (bandDirection r τ) n k| ≤ (1/davisAlpha+ε)*√n := by
  intro ε hε
  let δ := min ε 1 / 24
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/24 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have he : 24*δ ≤ ε := by unfold δ; linarith [min_le_left ε (1:ℝ)]
  have hevent : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, n-j ≤ j →
      fullPosterior μ n j ≤ (1/davisAlpha+ε)*√n := by
    filter_upwards [eventually_ge_atTop (100 : ℕ),hmod δ hδ,
      uniform_envelope_eventually (by positivity : 0 < 12*δ)] with n hn hm hu
    have ht : 10 ≤ √n := by
      exact Real.le_sqrt_of_sq_le (by norm_num;exact_mod_cast hn)
    have hp := positive_wordProb μ hpos n
    have hr (k : ℕ) (hk : k < n) (hs : n-k ≤ k) : prevRatio μ n k ≤ 1 :=
      (div_le_one (hp (k+1) hk)).mpr (wordProb_mono_step μ n k hk hs)
    have hlog (k : ℕ) (hk : k+1 < n) : prevRatio μ n (k+1) ≤ prevRatio μ n k := by
      apply (div_le_div_iff₀ (hp (k+2) hk) (hp (k+1) hk.le)).mpr
      simpa only [sq] using wordProb_log_convex μ n k hk
    have hstep (k : ℕ) (hk : k < n) (hs : n-k ≤ k) (hw : 2*(k:ℝ)-n ≤ 4*√n) :
        ((k:ℝ)+1)*prevRatio μ n k - ((n:ℝ)-k) ≤ δ*√n := by
      have hh := (hm k hk hs hw).trans (mul_le_mul_of_nonneg_left
        (wordProb_mono_step μ n k hk hs) (by positivity))
      rw [prevRatio, ← mul_div_assoc, sub_le_iff_le_add,div_le_iff₀ (hp _ hk)]
      linarith only [hh]
    have hfree (k : ℕ) (hk : k ≤ n) (hs : n-k ≤ k) :
        fullPosterior υ n k ≤ (1/davisAlpha+12*δ)*√n := by
      rw [uniform_posterior_identity υ uniform_gap_cdf n k hk hs]
      exact hu _ (by omega)
    exact fun k hk hs => (full_envelope μ ht hp hr hlog hδ hstep hδ' hfree k hk hs).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right he _) (by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hevent
  have hsmall : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ n < N, ∀ k ≤ n, ∀ r : ℝ,
      |wordPosterior μ (bandDirection r τ) n k| < ε := by
    apply (eventually_all_finite (finite_Iio N)).2
    intro n _
    apply (eventually_all_finite (finite_Iic n)).2
    intro k hk
    exact bandPosterior_small μ n k hk ε hε
  obtain ⟨τ,hτ,ht⟩ := (hsmall.and self_mem_nhdsWithin).exists
  refine ⟨τ,ht,fun r _ _ n k hn hk => ?_⟩
  rcases lt_or_ge n N with h|h
  · have hs : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
    have ha := davisAlpha_pos
    exact (hτ n h k hk r).le.trans ((le_add_of_nonneg_left (by positivity :
      0 ≤ 1 / davisAlpha)).trans (le_mul_of_one_le_right (by positivity) hs))
  · exact (bandPosterior_le_full μ r τ n k hk).trans (hN n h _ (by omega) (by omega))

end ThresholdHC.SharpConstants
end

/-!
# Critical posterior bound by adjacent word probabilities

The signed discrepancy has negligible positive integral in the central
region and is nonpositive outside it. The CDF comparison works also for
atomic laws. The recurrence then extends the estimate to all words.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

theorem posterior_bound (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
      |wordPosterior μ (bandDirection r τ) n k| ≤ (1/davisAlpha+ε)*√n := by
  apply posterior_of_moderate μ hpos
  intro ε hε
  obtain ⟨M,hM,h₁⟩ := postD_integral_small (ε/8) (by positivity)
  have hM' : 1 ≤ M := by linarith
  obtain ⟨C,hC,h₂⟩ := postD_smooth hM'
  have h₃ := posterior_cdf_comparison μ hpos hreg hM' hC (show 0 < ε/8 by positivity)
  filter_upwards [h₁,h₂,h₃,eventually_gt_atTop (0:ℕ)] with n hi hd hg hn
  intro k hk hl hm
  let S := {d : Gap | 2*d.val ≤ M/√n}
  have hS : MeasurableSet S := measurableSet_le
    (measurable_const.mul measurable_subtype_coe) measurable_const
  obtain ⟨he,hint⟩ := postD_integral_law μ hk
  have ht : (∫ d : Gap, postD n k (2*d.val) ∂μ) ≤
      ∫ d : Gap in S, postD n k (2*d.val) ∂μ := by
    rw [← integral_indicator hS]
    apply integral_mono hint (hint.indicator hS)
    intro d
    by_cases h : d ∈ S
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    have h' : M/√n < 2*d.val := lt_of_not_ge h
    exact postD_tail hk hl hm
      ((div_le_div_of_nonneg_right hM (sqrt_nonneg _)).trans h'.le) (by linarith [d.property.2])
  have hg' := hg (postD n k) (postD_differentiable n k) (hd k hk hl hm)
  have hu := mul_le_mul_of_nonneg_left (add_le_add_left (hi k hk hl hm) (ε/8))
    (mul_nonneg (sqrt_nonneg (n:ℝ)) (gapCDF_nonneg μ (1/(2*√n))))
  have hw := mul_le_mul_of_nonneg_left (postW_central_lower μ hn hk.le hl)
    (show 0 ≤ ε * √n by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
  rw [← he]
  exact (ht.trans hg').trans (by linarith only [hu, hw])

end ThresholdHC.SharpConstants
end

/-! # Critical minimax limits for general gap laws -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem critical_limits
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => prefixMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) :=
  critical_limits_of_posterior μ hinf hpos (hreg 2 (by norm_num)) (posterior_bound μ hpos hreg)

theorem linear_gap_critical {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 c)) :
    (¬Integrable (fun d : Gap => 1 / d.val) μ) ∧
    (∀ x : ℝ, 0 < x → 0 < gapCDF μ x) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < gapCDF μ x := by
    obtain ⟨y,hy,hy'⟩ := ((h.eventually (lt_mem_nhds hc)).and
      (show ∀ᶠ y : ℝ in 𝓝[>] 0, y ∈ Ioc 0 x from Ioc_mem_nhdsGT hx)).exists
    have hp : 0 < gapCDF μ y / y := hy
    rw [lt_div_iff₀ hy'.1, zero_mul] at hp
    exact hp.trans_le (gapCDF_mono μ hy'.2)
  refine ⟨?_,hp,?_⟩
  · intro hi
    have hlim := cappedMoment_log μ h
    have h0 := (tendsto_const_nhds (x := ∫ d : Gap, 1 / d.val ∂μ)).div_atTop Real.tendsto_log_atTop
    refine hc.not_ge (le_of_tendsto_of_tendsto hlim h0 ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    exact div_le_div_of_nonneg_right
      (integral_mono (cappedMoment_integrable μ (by linarith : 0 ≤ t)) hi
        (fun _ => min_le_right _ _)) (Real.log_pos ht).le
  · intro a ha
    have hm : Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
          ((continuous_const.mul continuous_id).tendsto (0:ℝ)) :
          Tendsto (fun x : ℝ => a*x) (𝓝[>] 0) (𝓝 (a*0)))
      filter_upwards [self_mem_nhdsWithin] with x hx using mul_pos ha hx
    have hr := ((h.comp hm).div h hc.ne').const_mul a
    rw [div_self hc.ne', mul_one] at hr
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h₀ : 0 < x := hx
    have := hp x h₀
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp

theorem linear_gap_limits {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun B => √B * prefixMinimax μ B / log B) atTop (𝓝 (c*davisAlpha/8)) ∧
    Tendsto (fun B => √B * hardTreeMinimax μ B / log B) atTop (𝓝 (c*davisAlpha/8)) ∧
    Tendsto (fun B => √B * heatWorst μ B / log B) atTop (𝓝 (c*davisAlpha/8)) := by
  obtain ⟨hi,hp,hr⟩ := linear_gap_critical μ hc h
  obtain ⟨_,he,hh,hw⟩ := critical_limits μ hi hp hr
  have shift (f : ℝ → ℝ)
      (hf : Tendsto (fun B => f B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4))) :
      Tendsto (fun B => √B * f B / log B) atTop (𝓝 (c*davisAlpha/8)) := by
    have ht := (modulus_linear_tail μ h).mul hf
    rw [show c / 2 * (davisAlpha / 4) = c*davisAlpha/8 by ring] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with B hB
    have hb := sqrt_pos.mpr (by linarith : 0 < B)
    have hω := cappedMoment_pos μ hb
    rw [cappedMoment_modulus μ hb] at hω
    have := pos_of_mul_pos_right hω hb.le
    have := log_pos hB
    field_simp
  exact ⟨shift _ he,shift _ hh,shift _ hw⟩

end ThresholdHC.SharpConstants
end
