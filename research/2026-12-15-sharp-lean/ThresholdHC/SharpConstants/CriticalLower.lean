import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.Modulus

/-!
# From a posterior envelope to a risk bound

The posterior estimate from §4 is kept as an explicit hypothesis. The
calculation below prices *every* finite stopping tree, including trees whose
leaves with the same balance are at different depths.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- A square-root posterior bound on every nonempty word bounds the exact
one-coin information supremum. -/
theorem oneCoinJ_le_of_posterior {h : Gap → ℝ} {H C : ℝ} (hb : ∀ d, |h d| ≤ H)
    (henv : ∀ n k : ℕ, 0 < n → k ≤ n → |wordPosterior μ h n k| ≤ C*√n) :
    oneCoinJ μ h ≤ C^2 := by
  let r := wordReward μ h
  let p := wordProb μ
  have leaf (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) : r n k ≤ C^2*((n:ℝ)*p n k) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (henv n k hn hk) 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    unfold r p
    rw [wordReward_posterior μ hb]
    linarith only [mul_le_mul_of_nonneg_left hsq (wordProb_nonneg μ n k)]
  have each (d n k : ℕ) (hn : 0 < n) (hk : k ≤ n) (a : StopTree d) :
      treeInformation r d n k a ≤ C^2*((n:ℝ)*p n k + treeWork p d n k a) := by
    induction d generalizing n k with
    | zero => simpa [treeWork,treeInformation] using leaf n k hn hk
    | succ d ih =>
      cases a with
      | none => simpa [treeWork,treeInformation] using leaf n k hn hk
      | some a =>
        apply (add_le_add (ih (n+1) k (by omega) (by omega) a.1)
          (ih (n+1) (k+1) (by omega) (by omega) a.2)).trans
        have hc : p (n+1) k + p (n+1) (k+1) = p n k := wordProb_children μ n k hk
        simp only [treeWork,Nat.cast_succ]
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith only [congrArg (fun x => ((n:ℝ)+1)*x) hc]
  let : Nonempty ((N : ℕ) × (StopTree N × StopTree N)) := ⟨⟨0,(),()⟩⟩
  apply ciSup_le
  rintro ⟨d,a⟩
  apply (div_le_iff₀ (rootWork_pos μ d a)).mpr
  apply (add_le_add (each d 1 0 (by norm_num) (by norm_num) a.1)
    (each d 1 1 (by norm_num) (by norm_num) a.2)).trans
  have hc : p 1 0 + p 1 1 = 1 :=
    (wordProb_children μ 0 0 le_rfl).trans (wordProb_root μ)
  unfold rootWork
  change _ ≤ C^2*(1+treeWork p d 1 0 a.1+treeWork p d 1 1 a.2)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  push_cast
  linarith only [hc]

/-- The reciprocal drift on the closed interval of drift magnitudes
`[r,τ]`, zero outside. -/
def bandDirection (r τ : ℝ) (d : Gap) : ℝ :=
  if r ≤ 2*d.val ∧ 2*d.val ≤ τ then 1/(2*d.val) else 0

theorem bandDirection_measurable (r τ : ℝ) : Measurable (bandDirection r τ) := by
  unfold bandDirection
  apply Measurable.ite
  · have m : Measurable (fun d : Gap => 2*d.val) := by fun_prop
    exact (measurableSet_le measurable_const m).inter (measurableSet_le m measurable_const)
  · fun_prop
  · exact measurable_const

theorem bandDirection_bound {r : ℝ} (hr : 0 < r) (τ : ℝ) (d : Gap) :
    |bandDirection r τ d| ≤ 1/r := by
  unfold bandDirection
  split_ifs with h
  · rw [abs_of_pos (one_div_pos.mpr (hr.trans_le h.1))]
    exact one_div_le_one_div_of_le hr h.1
  · rw [abs_zero]
    positivity

/-- The finite-budget critical estimate. The local parameter is
`1/(ε√B)`, the lower cutoff is `1/(ε²√B)`. -/
theorem band_risk_bound {ε τ C t R : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hε' : ε < 1)
    (hR : ApproximableRisk μ (t^2) (R^2)) (hRn : 0 ≤ R)
    (henv : ∀ n k : ℕ, 0 < n → k ≤ n →
      |wordPosterior μ (bandDirection (2/(2*ε^2*t)) τ) n k| ≤ C*√n) :
    (∫ d, bandDirection (2/(2*ε^2*t)) τ d ∂μ) /
      (2*√(C^2/(1-ε)^2 + π^2*ε^2)) ≤ t*R := by
  let r := 2/(2*ε^2*t)
  let u := 1/(ε*t)
  let h := bandDirection r τ
  let m := ∫ d, h d ∂μ
  let J := oneCoinJ μ h
  let D := C^2/(1-ε)^2 + π^2*ε^2
  have hr : 0 < r := by unfold r; positivity
  have hu : 0 < u := by unfold u; positivity
  have e : u*(1/r) = ε := by unfold r u; field_simp
  have hj : 0 ≤ J :=
    (show 0 ≤ 4*(∫ d : Gap, (d:ℝ)*h d ∂μ)^2 by positivity).trans
      (oneCoinJ_one_flip μ (bandDirection_bound hr τ))
  have hj' : J ≤ C^2 := oneCoinJ_le_of_posterior μ (bandDirection_bound hr τ) henv
  have H := hR.lower_bound μ (sq_nonneg t) (bandDirection_measurable r τ)
    (bandDirection_bound hr τ) hu (e.trans_lt hε')
  rw [e] at H
  have Dpos : 0 < D := by unfold D; positivity
  have hden : 0 < t^2*J/(1-ε)^2 + π^2/u^2 := by positivity
  have hprice : t^2*J/(1-ε)^2 + π^2/u^2 ≤ t^2*D := by
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj' (sq_nonneg t)) (sq_nonneg (1-ε))
    have he : π^2/u^2 = t^2*(π^2*ε^2) := by unfold u; field_simp
    unfold D
    rw [mul_add, ← mul_div_assoc, he]
    exact add_le_add hh le_rfl
  have h₁ : m^2/4 ≤ R^2*(t^2*D) :=
    ((div_le_iff₀ hden).mp H).trans (mul_le_mul_of_nonneg_left hprice (sq_nonneg _))
  change m/(2*√D) ≤ t*R
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow (2:ℝ),Real.sq_sqrt Dpos.le,div_le_iff₀ (by positivity)]
  linarith only [h₁]

end ThresholdHC.SharpConstants
end

/-!
The signal in the moving drift band [2/t, τ] accounts for asymptotically
all of the capped moment, even when either endpoint carries mass.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter Set
open scoped Topology
open ThresholdHC.Tier6 (Gap)

theorem bandDirection_sandwich (μ : Measure Gap) [IsProbabilityMeasure μ]
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    let m := ∫ d, bandDirection (2/t) τ d ∂μ
    cappedMoment μ t / 2 - t * gapCDF μ (1/t) - 1/τ ≤ m ∧ m ≤ cappedMoment μ t / 2 := by
  let f (d : Gap) := min t (1 / d.val) / 2
  let g := bandDirection (2/t) τ
  let b := {d : Gap | d.val ≤ 1 / t}.indicator (fun _ => t)
  have hs : MeasurableSet {d : Gap | d.val ≤ 1 / t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hf : Integrable f μ := (cappedMoment_integrable μ ht.le).div_const _
  have hg : Integrable g μ := (integrable_const (1/(2/t))).mono'
    (bandDirection_measurable _ _).aestronglyMeasurable
    (Eventually.of_forall fun d => by
      rw [Real.norm_eq_abs]
      exact bandDirection_bound (by positivity) _ d)
  have hb : Integrable b μ := (integrable_const _).indicator hs
  have hbi : (∫ d, b d ∂μ) = t * gapCDF μ (1/t) := by
    unfold b
    rw [integral_indicator hs]
    simp [gapCDF, mul_comm, Measure.real]
  have hfi : (∫ d, f d ∂μ) = cappedMoment μ t / 2 := integral_div _ _
  have bounds (d : Gap) : f d - b d - 1/τ ≤ g d ∧ g d ≤ f d := by
    have hd := d.property.1
    have hf0 : 0 ≤ f d := div_nonneg (le_min ht.le (by positivity)) (by norm_num)
    have hb0 : 0 ≤ b d := indicator_nonneg (fun _ _ => ht.le) _
    have hτ' : 0 < 1 / τ := by positivity
    unfold g bandDirection
    split_ifs with h
    · have h' : 1 / d.val ≤ t := (div_le_iff₀ hd).2 (by
        have := (div_le_iff₀ ht).1 h.1
        nlinarith)
      have e : f d = 1/(2*d.val) := by unfold f; rw [min_eq_right h']; ring
      constructor <;> linarith
    · refine ⟨?_, hf0⟩
      by_cases hl : 2 / t ≤ 2 * d.val
      · have he : τ < 2 * d.val := lt_of_not_ge (fun hh => h ⟨hl, hh⟩)
        have hle : f d ≤ 1 / τ := calc
          _ ≤ 1 / d.val / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
          _ = 1 / (2 * d.val) := by ring
          _ ≤ _ := one_div_le_one_div_of_le hτ he.le
        linarith
      · have he : d.val ≤ 1 / t := (le_div_iff₀ ht).2 (by
          have := (lt_div_iff₀ ht).1 (lt_of_not_ge hl)
          nlinarith)
        have hb' : b d = t := indicator_of_mem he _
        have hf' : f d ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        linarith
  constructor
  · have hlo := integral_mono ((hf.sub hb).sub (integrable_const (1/τ))) hg
      (fun d => (bounds d).1)
    simp only [Pi.sub_apply] at hlo
    rw [integral_sub (show Integrable (fun d => f d - b d) μ from hf.sub hb) (integrable_const _),
      integral_sub hf hb, hfi, hbi,
      integral_const, probReal_univ, one_smul] at hlo
    exact hlo
  · exact (integral_mono hg hf (fun d => (bounds d).2)).trans_eq hfi

theorem bandDirection_limit (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun t => (∫ d, bandDirection (2/t) τ d ∂μ) / cappedMoment μ t) atTop (𝓝 (1/2)) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ)/2)).sub
    (cappedMoment_negligible μ hpos hdyad)).sub
    ((tendsto_const_nhds (x := 1/τ)).div_atTop (cappedMoment_diverges μ hinf))
  rw [sub_zero, sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hh := div_le_div_of_nonneg_right (bandDirection_sandwich μ ht hτ).1
      (cappedMoment_pos μ ht).le
    rw [sub_div, sub_div, div_right_comm, div_self (cappedMoment_pos μ ht).ne'] at hh
    exact hh
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_le_iff₀ (cappedMoment_pos μ ht)]
    convert (bandDirection_sandwich μ ht hτ).2 using 1
    ring

end ThresholdHC.SharpConstants
end

/-!
# Removing the drift cutoffs in the word posterior

No regular variation assumption is needed here. Although the uncut
direction itself may fail to be integrable, the signed probability of a
fixed word vanishes at least linearly at zero. Reflection reduces the
uncut bound to words with nonnegative balance.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- The uncut reciprocal-drift posterior. On a null word the value is zero. -/
def fullPosterior (n k : ℕ) : ℝ :=
  (∫ d, wordSigned n k d * (1/(2*d.val)) ∂μ) / wordProb μ n k

/-- Cancellation at zero, directly from the two word recursions. -/
theorem wordSigned_linear (n k : ℕ) (hk : k ≤ n) (d : Gap) :
    |wordSigned n k d| ≤ n*d.val := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,wordSigned]
  | succ n ih =>
    have hd := d.property.1
    have hg (j : ℕ) : 0 ≤ 2*d.val*wordMass n j d :=
      mul_nonneg (by positivity) (wordMass_nonneg n j d)
    have hu (j : ℕ) : 2*d.val*wordMass n j d ≤ 2*d.val := by
      exact mul_le_of_le_one_right (by positivity) (word_bounds n j d).2
    have hn : 0 ≤ (n:ℝ)*d.val := by positivity
    rw [abs_le,Nat.cast_succ]
    cases k with
    | zero =>
      rw [(word_children n 0 (Nat.zero_le n) d).2.2.1]
      obtain ⟨hl,hr⟩ := abs_le.mp (ih 0 (Nat.zero_le n))
      constructor <;> linarith only [hl,hr,hd,hn,hg 0,hu 0]
    | succ k =>
      have h : k ≤ n := by omega
      rw [(word_children n k h d).2.2.2]
      obtain ⟨hl,hr⟩ := abs_le.mp (ih k h)
      constructor <;> linarith only [hl,hr,hd,hn,hg k,hu k]

theorem integrable_fullPosterior (n k : ℕ) (hk : k ≤ n) :
    Integrable (fun d => wordSigned n k d * (1/(2*d.val))) μ := by
  apply (integrable_const ((n:ℝ)/2)).mono'
  · unfold wordSigned
    fun_prop
  · filter_upwards [] with d
    have hd := d.property.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*d.val))]
    apply (mul_le_mul_of_nonneg_right (wordSigned_linear n k hk d) (by positivity)).trans
    exact le_of_eq (by field_simp)

private theorem power_reflection {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a)
    {i j : ℕ} (hj : j ≤ i) : b^i*a^j ≤ a^i*b^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  have ha := hb.trans h
  rw [pow_add,pow_add]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h m)
    (show 0 ≤ a^j*b^j by positivity)
  linarith only [e]

theorem wordSigned_nonneg (n k : ℕ) (h : n-k ≤ k) (d : Gap) :
    0 ≤ wordSigned n k d := by
  unfold wordSigned
  have hd := d.property.1
  apply div_nonneg _ (by norm_num)
  exact sub_nonneg.mpr (power_reflection (by linarith [d.property.2]) (by linarith) h)

omit [IsProbabilityMeasure μ] in
theorem fullPosterior_nonneg (n k : ℕ) (_hk : k ≤ n) (h : n-k ≤ k) :
    0 ≤ fullPosterior μ n k := by
  apply div_nonneg (integral_nonneg _) (wordProb_nonneg μ _ _)
  intro d
  have hd := d.property.1
  exact mul_nonneg (wordSigned_nonneg n k h d) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem wordProb_reflected (n k : ℕ) (hk : k ≤ n) :
    wordProb μ n (n-k) = wordProb μ n k := by
  unfold wordProb
  apply integral_congr_ae
  filter_upwards [] with d
  unfold wordMass
  rw [Nat.sub_sub_self hk]
  ring

theorem wordSigned_reflected (n k : ℕ) (hk : k ≤ n) (d : Gap) :
    wordSigned n (n-k) d = -wordSigned n k d := by
  unfold wordSigned
  rw [Nat.sub_sub_self hk]
  ring

theorem bandPosterior_le_full (r τ : ℝ) (n k : ℕ) (hk : k ≤ n) :
    |wordPosterior μ (bandDirection r τ) n k| ≤ fullPosterior μ n (max k (n-k)) := by
  have hmax : max k (n-k) ≤ n := by omega
  have he : wordProb μ n (max k (n-k)) = wordProb μ n k := by
    rcases le_total k (n-k) with h|h
    · rw [max_eq_right h,wordProb_reflected μ n k hk]
    · rw [max_eq_left h]
  rw [wordPosterior,abs_div,abs_of_nonneg (wordProb_nonneg μ n k),fullPosterior,he]
  apply div_le_div_of_nonneg_right _ (wordProb_nonneg μ n k)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_fullPosterior μ n _ hmax)
  filter_upwards [] with d
  have hd := d.property.1
  have hs : |wordSigned n k d| = wordSigned n (max k (n-k)) d := by
    rcases le_total k (n-k) with h|h
    · rw [max_eq_right h,wordSigned_reflected n k hk]
      have h₀ := wordSigned_nonneg n (n-k) (by omega) d
      rw [wordSigned_reflected n k hk] at h₀
      exact abs_of_nonpos (by linarith)
    · rw [max_eq_left h,abs_of_nonneg (wordSigned_nonneg n k h d)]
  rw [Real.norm_eq_abs,abs_mul,← hs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold bandDirection
  split_ifs
  · exact (abs_of_pos (by positivity)).le
  · rw [abs_zero]; positivity

/-- At fixed depth the band posterior tends to zero as the upper cutoff
shrinks, uniformly over *every* lower cutoff, including empty bands. -/
theorem bandPosterior_small (n k : ℕ) (hk : k ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ r : ℝ, |wordPosterior μ (bandDirection r τ) n k| < ε := by
  let f := fun d : Gap => |wordSigned n k d * (1/(2*d.val))|
  let g := fun τ : ℝ => {d : Gap | 2*d.val ≤ τ}.indicator f
  have hi : Integrable f μ := (integrable_fullPosterior μ n k hk).abs
  have hs (τ : ℝ) : MeasurableSet {d : Gap | 2*d.val ≤ τ} :=
    measurableSet_le (by fun_prop) measurable_const
  have hg (τ : ℝ) : Integrable (g τ) μ := hi.indicator (hs τ)
  have ht : Tendsto (fun τ => ∫ d, g τ d ∂μ) (𝓝[>] 0) (𝓝 (∫ _ : Gap, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun τ => (hg τ).aestronglyMeasurable) ?_ hi ?_
    · refine Eventually.of_forall fun τ => ae_of_all _ fun d => ?_
      rw [Real.norm_eq_abs]
      have hp : 0 ≤ f d := abs_nonneg _
      by_cases h : 2*d.val ≤ τ <;> simp [g,h,abs_of_nonneg hp,hp]
    · refine ae_of_all _ fun d => tendsto_const_nhds.congr' ?_
      have hd := d.property.1
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by positivity : 0 < 2*d.val))] with τ hτ
      change τ < 2*d.val at hτ
      simp [g,not_le.mpr hτ]
  have hl := ht.div_const (wordProb μ n k)
  rw [integral_zero,zero_div] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with τ hτ r
  apply lt_of_le_of_lt _ hτ
  rw [wordPosterior,abs_div,abs_of_nonneg (wordProb_nonneg μ n k)]
  apply div_le_div_of_nonneg_right _ (wordProb_nonneg μ n k)
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hg τ)
  filter_upwards [] with d
  rw [Real.norm_eq_abs]
  by_cases h : 2*d.val ≤ τ
  · simp only [g,Set.indicator_of_mem (show d ∈ {d : Gap | 2*d.val ≤ τ} from h)]
    unfold bandDirection f
    split_ifs
    · exact le_rfl
    · rw [mul_zero,abs_zero]; exact abs_nonneg _
  · simp [g,h,bandDirection]

end ThresholdHC.SharpConstants
end

/-!
# Critical lower bound from the all-word posterior estimate

Use `ε` both for the slack in the posterior envelope and for the reciprocal
of the paper's parameter `K₀`. First send the budget to infinity at fixed
`ε`, then send `ε` to zero from above. The liminf is in the extended
nonnegative reals, so no upper estimate on the risks is needed.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

private theorem ratio_of_band {t R m D : ℝ} (ht : 0 < t)
    (h : m/D ≤ t*R) :
    (m / cappedMoment μ t) / D ≤ R / modulus μ (1/t) := by
  have hp := cappedMoment_pos μ ht
  have he := cappedMoment_modulus μ ht
  calc
    _ = (m/D) / cappedMoment μ t := by ring
    _ ≤ (t*R) / cappedMoment μ t := div_le_div_of_nonneg_right h hp.le
    _ = _ := by rw [he,mul_div_mul_left _ _ ht.ne']

private theorem critical_constant_limit {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε : ℝ =>
      (1/2)/(2*√((1/α+ε)^2/(1-ε)^2 + π^2*ε^2))) (𝓝[>] 0) (𝓝 (α/4)) := by
  let f := fun ε : ℝ => (1/2)/(2*√((1/α+ε)^2/(1-ε)^2 + π^2*ε^2))
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num <;> positivity)
  have he : f 0 = α/4 := by
    unfold f
    simp only [add_zero,sub_zero,one_pow,div_one,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,mul_zero,Real.sqrt_sq (by positivity : 0 ≤ 1/α)]
    field_simp
    norm_num
  rw [← he]
  exact hc.continuousWithinAt.tendsto

/-- Sharp lower constant, conditional on the all-word posterior estimate
and finite approximability of the risk. The scaling assumptions use only
the ratio at 2 in addition to positivity and divergent inverse moment. -/
theorem critical_lower_of_posterior
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    {α : ℝ} (hα : 0 < α)
    (hpost : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
        |wordPosterior μ (bandDirection r τ) n k| ≤ (1/α+ε)*√n)
    (R : ℝ → ℝ)
    (hR : ∀ᶠ B : ℝ in atTop, 0 ≤ R B ∧ ApproximableRisk μ B ((R B)^2)) :
    ENNReal.ofReal (α/4) ≤
      liminf (fun B => ENNReal.ofReal (R B / modulus μ (1 / √B))) atTop := by
  apply le_of_tendsto (ENNReal.tendsto_ofReal (critical_constant_limit hα))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε hε hε'
  change 0 < ε at hε
  change ε < 1 at hε'
  obtain ⟨τ,hτ,henv⟩ := hpost ε hε
  let c := 2*ε^2
  let D := 2*√((1/α+ε)^2/(1-ε)^2 + π^2*ε^2)
  have hc : 0 < c := by unfold c; positivity
  have hscale := Real.tendsto_sqrt_atTop.const_mul_atTop hc
  have hm := (bandDirection_limit μ hinf hpos hdyad hτ).comp hscale
  have hs := (cappedMoment_slow μ hpos hdyad hc).comp Real.tendsto_sqrt_atTop
  have hlim : Tendsto (fun B => ((∫ d, bandDirection (2/(c*√B)) τ d ∂μ) /
      cappedMoment μ (√B))/D) atTop (𝓝 ((1/2)/D)) := by
    have hl := (hm.mul hs).div_const D
    rw [mul_one] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ (cappedMoment_pos μ (mul_pos hc (Real.sqrt_pos.mpr hB))).ne']
  change ENNReal.ofReal ((1/2)/D) ≤ _
  rw [← (ENNReal.tendsto_ofReal hlim).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hR,
    (hscale.const_div_atTop 2).eventually (gt_mem_nhds hτ)] with B hB hR' hcut
  have ht := Real.sqrt_pos.mpr hB
  have hR'' : ApproximableRisk μ ((√B)^2) ((R B)^2) := by
    rw [Real.sq_sqrt hB.le]
    exact hR'.2
  apply ENNReal.ofReal_le_ofReal
  exact ratio_of_band μ ht (band_risk_bound μ ht hε hε' hR'' hR'.1
    (henv (2/(c*√B)) (by positivity) hcut))

end ThresholdHC.SharpConstants
end
