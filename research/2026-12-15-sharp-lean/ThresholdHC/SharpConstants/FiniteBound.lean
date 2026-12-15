import ThresholdHC.SharpConstants.HeatMoments
import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.TreeDual

/-! The finite-moment upper bound on the dual from the heat comparator. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Filter Real
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap)

theorem oneCoinDual_lt_top_of_heat (μ : Measure Gap) [IsProbabilityMeasure μ]
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)
    (H : ∀ (h : Gap → ℝ), Measurable h → (∃ M, ∀ d, |h d| ≤ M) → ∀ N : ℕ, ∀ c : ℝ,
      2*c*(∫ d : Gap, heatCappedMean (2*d.val) N * h d ∂μ) ≤
        oneCoinJ μ h * (∫ d : Gap, heatCappedWork (2*d.val) N ∂μ) +
        c^2 * (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ)) : oneCoinDual μ < ⊤ := by
  obtain ⟨K,hK,hcap⟩ := heat_caps
  let L := K * (∫ d : Gap, (d:ℝ)⁻¹ ∂μ) + 1
  have hp : 0 < L := by
    have h₀ : 0 ≤ ∫ d : Gap, (d:ℝ)⁻¹ ∂μ := integral_nonneg
      (fun d => inv_nonneg.mpr d.property.1.le)
    unfold L
    positivity
  have hd (d : Gap) : 0 < 2*d.val ∧ 2*d.val ≤ 1 :=
    ⟨by linarith [d.property.1],by linarith [d.property.2]⟩
  have hbound (f : Gap → ℝ) (N : ℕ)
      (hf : ∀ d, 0 ≤ f d ∧ f d ≤ K * min (√(N:ℝ)) (1/(2*d.val))) : (∫ d, f d ∂μ) ≤ L := by
    apply le_trans (integral_mono_of_nonneg (ae_of_all _ (fun d => (hf d).1)) (hI.const_mul K) ?_)
    · rw [integral_const_mul]
      exact le_add_of_nonneg_right zero_le_one
    · filter_upwards [] with d
      have h := d.property.1
      have he : 1 / (2*d.val) ≤ (d:ℝ)⁻¹ := by
        rw [← one_div (d:ℝ)]
        exact one_div_le_one_div_of_le h (by linarith)
      exact (hf d).2.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans he) hK.le)
  apply lt_of_le_of_lt (b := ENNReal.ofReal (L^2)) _ ENNReal.ofReal_lt_top
  unfold oneCoinDual
  apply iSup_le
  rintro ⟨h,hm,M,hb⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb ⟨1/2, by norm_num⟩)
  have hj : 0 ≤ oneCoinJ μ h := (show 0 ≤ 4 * (∫ d : Gap, (d:ℝ) * h d ∂μ)^2 by positivity).trans
    (oneCoinJ_one_flip μ hb)
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun N (d : Gap) => heatCappedMean (2*d.val) N * h d)
    (f := fun d => 1/2 * h d) (fun _ => (1/2 + (1 + 4*exp 55)) * M)
    (fun N => ((show Measurable (fun d : Gap => heatCappedMean (2*d.val) N) by
      exact ((continuous_heatCappedMean N).comp
        (show Continuous (fun d : Gap => 2*d.val) by fun_prop)).measurable).mul hm).aestronglyMeasurable)
    (integrable_const _) (fun N => ae_of_all _ (fun d => by
      rw [Real.norm_eq_abs,abs_mul]
      apply mul_le_mul _ (hb d) (abs_nonneg _) (by positivity)
      have ha := heatCappedMean_bias (hd d).1 (hd d).2 N
      have hu := mul_le_of_le_one_right (show 0 ≤ 1+4*exp 55 by positivity)
        (Real.exp_le_one_iff.mpr (show -((2*d.val*√(N:ℝ))^2)/8 ≤ 0 by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
      exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩))
    (ae_of_all _ (fun d => by
      have ha := (heat_calibration (show |2*d.val| ≤ 1 by
        rw [abs_of_pos (hd d).1];exact (hd d).2) (hd d).1.ne').tendsto_sum_nat
      rw [ite_eq_left (hd d).1] at ha
      exact ha.mul_const (h d)))
  rw [integral_const_mul] at ht
  let z := ∫ d, h d ∂μ
  let c := z / (2*L)
  have h₁ : 2*c*(1/2*z) ≤ oneCoinJ μ h * L + c^2*L := by
    apply le_of_tendsto (ht.const_mul (2*c))
    filter_upwards [] with N
    exact (H h hm ⟨M,hb⟩ N c).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hbound _ N (fun d => (hcap _ (hd d).1 (hd d).2 N).1)) hj)
      (mul_le_mul_of_nonneg_left (hbound _ N (fun d => (hcap _ (hd d).1 (hd d).2 N).2.1)) (sq_nonneg _)))
  unfold c at h₁
  field_simp at h₁
  change ENNReal.ofReal (z^2) / (4 * ENNReal.ofReal (oneCoinJ μ h)) ≤ _
  rw [ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inl (by finiteness)),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [h₁])

end ThresholdHC.SharpConstants
end

/-!
# Pricing the randomized heat rule by the deterministic Bellman value

For a fixed direction, charge every live word its fair-sign probability
times the deterministic information price. At each depth the terminal
reward plus the remaining Bellman value costs no more than the previous
value plus that charge. Randomized continuation is handled directly by
the stop and live masses, including the last natural stop at the cap.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

/-- Fair-flip mass times 2^n is the total path weight, before applying
the probability (or signed probability) of each particular word. -/
def heatWords (n : ℕ) (F G : ℕ → ℕ → ℝ) :=
  heatRow n (fun u v => 2^n * F u v * G u v)

theorem heatWords_step (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    heatWords (n+1) (heatIncoming 0 F) G =
      heatWords n F (fun a b => G a (b+1) + G (a+1) b) := by
  let L (a b : ℕ) := 2^n * F a b * G a (b+1)
  let R (a b : ℕ) := 2^n * F a b * G (a+1) b
  have he (u v : ℕ) : 2^(n+1)*heatIncoming 0 F u v * G u v =
      heatIncoming (-1) L u v + heatIncoming 1 R u v := by
    cases u <;> cases v <;> simp [heatIncoming, L, R, pow_succ] <;> ring
  unfold heatWords
  rw [heatRow_congr (fun u v _ => he u v), heatRow_add, heatRow_incoming, heatRow_incoming,
    ← heatRow_add]
  refine heatRow_congr fun u v _ => ?_
  unfold L R
  ring

theorem heatWords_stop_live (n : ℕ) (G : ℕ → ℕ → ℝ) :
    heatWords (n+1) (heatStop 0 n) G + heatWords (n+1) (heatLive 0 (n+1)) G =
      heatWords n (heatLive 0 n) (fun a b => G a (b+1) + G (a+1) b) := by
  rw [← heatWords_step, heatWords, heatWords, heatWords, ← heatRow_add]
  refine heatRow_congr fun u v _ => ?_
  rw [← add_mul, ← mul_add, heatStop_add_live]

private theorem heatWords_mono {n : ℕ} {F G H : ℕ → ℕ → ℝ}
    (hf : ∀ a b, a+b=n → 0 ≤ F a b)
    (h : ∀ a b, a+b=n → G a b ≤ H a b) :
    heatWords n F G ≤ heatWords n F H := by
  refine heatRow_le fun a b hab => ?_
  exact mul_le_mul_of_nonneg_left (h _ _ hab) (mul_nonneg (by positivity) (hf _ _ hab))

private theorem heatWords_charge (n : ℕ) (F G H : ℕ → ℕ → ℝ) (c : ℝ) :
    heatWords n F (fun a b => G a b + c*H a b) = heatWords n F G + c*heatWords n F H := by
  unfold heatWords
  rw [mul_comm c (heatRow _ _), ← heatRow_mul, ← heatRow_add]
  refine heatRow_congr fun u v _ => ?_
  ring

theorem heatWords_bellman (r w : ℕ → ℕ → ℝ) (κ : ℝ) (N : ℕ)
    (hroot : bellman r w κ N 0 0 ≤ 0) (hr : ∀ n k, 0 ≤ r n k) :
    (∑ i ∈ Finset.range N, heatWords (i+1) (heatStop 0 i) (fun u _ => r (i+1) u)) ≤
      κ * ∑ i ∈ Finset.range N, heatWords i (heatLive 0 i) (fun u _ => w i u) := by
  let B (n u _v : ℕ) := bellman r w κ (N-n) n u
  let V (n : ℕ) := heatWords n (heatLive 0 n) (B n)
  have he (n : ℕ) (hn : n < N) :
      heatWords (n+1) (heatStop 0 n) (fun u _ => r (n+1) u) + V (n+1) ≤
        V n + κ * heatWords n (heatLive 0 n) (fun u _ => w n u) := by
    have h₁ : heatWords (n+1) (heatStop 0 n) (fun u _ => r (n+1) u) ≤
        heatWords (n+1) (heatStop 0 n) (B (n+1)) := by
      refine heatWords_mono (heatStop_nonneg (by norm_num : |(0:ℝ)| ≤ 1) n) fun u v _ => ?_
      unfold B
      cases N-(n+1) with
      | zero => exact le_rfl
      | succ l => exact le_max_left _ _
    refine (add_le_add_left h₁ _).trans ?_
    unfold V
    rw [heatWords_stop_live, ← heatWords_charge]
    refine heatWords_mono (heatLive_nonneg (by norm_num : |(0:ℝ)| ≤ 1) n) fun u v _ => ?_
    unfold B
    rw [show N-n=N-(n+1)+1 by omega, bellman]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  have hall (n : ℕ) (hn : n ≤ N) :
      (∑ i ∈ Finset.range n, heatWords (i+1) (heatStop 0 i) (fun u _ => r (i+1) u)) + V n ≤
        κ * ∑ i ∈ Finset.range n, heatWords i (heatLive 0 i) (fun u _ => w i u) := by
    induction n with
    | zero => simpa [V, B, heatWords, heatRow, heatLive] using hroot
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih (by omega), he n hn]
  have hv : 0 ≤ V N := by
    unfold V heatWords heatRow
    refine Finset.sum_nonneg fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have hl := heatLive_nonneg (by norm_num : |(0:ℝ)| ≤ 1) N u (N-u) (by omega)
    simp only [B, Nat.sub_self, bellman]
    exact mul_nonneg (mul_nonneg (by positivity) hl) (hr _ _)
  exact (le_add_of_nonneg_right hv).trans (hall N le_rfl)

/-- Cauchy's inequality in its quadratic variational form. It holds for
all scalar multipliers, including when a word has zero probability. -/
theorem heatWords_dual (μ : Measure Gap) [IsProbabilityMeasure μ] {h : Gap → ℝ} {M : ℝ}
    (hb : ∀ d, |h d| ≤ M) (N : ℕ) (c : ℝ) :
    2*c*(∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
      (fun u v => (∫ d, wordSigned (n+1) u d * h d ∂μ) * heatPay (n+1) u v)) ≤
    oneCoinJ μ h * (∑ n ∈ Finset.range N, heatWords n (heatLive 0 n)
      (fun u _ => wordProb μ n u)) +
    c^2 * (∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
      (fun u v => wordProb μ (n+1) u * heatPay (n+1) u v ^ 2)) := by
  have hh := heatWords_bellman _ _ _ N (oneCoinJ_bellman μ hb N)
    (fun n k => div_nonneg (sq_nonneg _) (wordProb_nonneg μ n k))
  refine le_trans ?_ (add_le_add_left hh _)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  unfold heatWords
  rw [mul_comm (2*c), mul_comm (c^2), ← heatRow_mul, ← heatRow_mul, ← heatRow_add]
  refine heatRow_le fun u v hn => ?_
  dsimp only
  rw [wordReward_posterior μ hb, ← wordPosterior_mul μ hb]
  have hp := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2^(n+1) by positivity)
    (heatStop_nonneg (by norm_num : |(0:ℝ)| ≤ 1) n u v hn)) (wordProb_nonneg μ (n+1) u)
  linarith only [mul_nonneg hp (sq_nonneg (wordPosterior μ h (n+1) u - c * heatPay (n+1) u v))]

end ThresholdHC.SharpConstants
end

/-! # From heat-path multiplicities to fair-sign expectations -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap)

theorem heatLike_word (d : Gap) (n u v : ℕ) (hn : u+v=n) :
    heatLike (2*d.val) u v = 2^n * (wordMass n u d + wordSigned n u d) ∧
    heatLike (-(2*d.val)) u v = 2^n * (wordMass n u d - wordSigned n u d) := by
  have hp : 1+2*d.val = 2*(1/2+d.val) := by ring
  have hm : 1-2*d.val = 2*(1/2-d.val) := by ring
  simp only [heatLike, wordMass, wordSigned, show n-u=v by omega, sub_neg_eq_add, ← sub_eq_add_neg,
    hp, hm, mul_pow]
  rw [← hn, pow_add]
  constructor <;> ring

private theorem heatStop_scale (x : ℝ) (n u v : ℕ) (hn : u+v=n+1) :
    heatStop x n u v = heatLike x u v * heatStop 0 n u v := by
  rw [heatStop, heatStop, heatIncoming_eq _ _ _ _ hn, heatIncoming_eq _ _ _ _ hn]
  simp [heatLike, mul_assoc]

private theorem heat_work_words (d : Gap) (N : ℕ) :
    heatCappedWork (2*d.val) N =
      ∑ n ∈ Finset.range N, heatWords n (heatLive 0 n) (fun u _ => wordMass n u d) := by
  have h (n : ℕ) : heatRow n (heatLive (2*d.val) n) + heatRow n (heatLive (-(2*d.val)) n) =
      heatWords n (heatLive 0 n) (fun u _ => wordMass n u d) * 2 := by
    rw [heatWords, ← heatRow_mul, ← heatRow_add]
    refine heatRow_congr fun u v hn => ?_

    rw [heatLive_eq _ _ _ _ hn, heatLive_eq _ _ _ _ hn, heatLive_fair _ _ _ hn,
      (heatLike_word d n u v hn).1, (heatLike_word d n u v hn).2]
    ring
  have ht := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n _ => h n)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at ht
  change heatCappedWork (2*d.val) N + heatCappedWork (-(2*d.val)) N = _ at ht
  rw [heatCappedWork_neg] at ht
  linarith

private theorem heat_second_words (d : Gap) (N : ℕ) :
    heatCappedSecond (2*d.val) N =
      ∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
        (fun u v => wordMass (n+1) u d * heatPay (n+1) u v ^ 2) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : heatPaidSq (2*d.val) n + heatPaidSq (-(2*d.val)) n =
      heatWords (n+1) (heatStop 0 n)
        (fun u v => wordMass (n+1) u d * heatPay (n+1) u v ^ 2) * 2 := by
    rw [heatPaidSq, heatPaidSq, heatWords, ← heatRow_mul, ← heatRow_add]
    refine heatRow_congr fun u v hn => ?_

    rw [heatStop_scale _ _ _ _ hn, heatStop_scale (-(2*d.val)) _ _ _ hn,
      (heatLike_word d _ u v hn).1, (heatLike_word d _ u v hn).2]
    ring
  rw [heatPaidSq_neg] at h
  linarith

private theorem heat_mean_words (d : Gap) (N : ℕ) (t : ℝ) :
    heatCappedMean (2*d.val) N * t =
      ∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
        (fun u v => wordSigned (n+1) u d * t * heatPay (n+1) u v) := by
  have h (n : ℕ) : (heatPaid (2*d.val) n - heatPaid (-(2*d.val)) n)*t =
      heatWords (n+1) (heatStop 0 n)
        (fun u v => wordSigned (n+1) u d * t * heatPay (n+1) u v) * 2 := by
    rw [heatPaid, heatPaid, heatWords, ← heatRow_sub, ← heatRow_mul, ← heatRow_mul]
    refine heatRow_congr fun u v hn => ?_

    rw [heatStop_scale _ _ _ _ hn, heatStop_scale (-(2*d.val)) _ _ _ hn,
      (heatLike_word d _ u v hn).1, (heatLike_word d _ u v hn).2]
    ring
  have ht := Finset.sum_congr (s₁ := Finset.range N) rfl (fun n _ => h n)
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib] at ht
  change (heatCappedMean (2*d.val) N - heatCappedMean (-(2*d.val)) N)*t = _ at ht
  rw [heatCappedMean_neg] at ht
  linarith

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integrate_heat_words (N : ℕ) (l : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℝ)
    (G : ℕ → ℕ → ℕ → Gap → ℝ) (h : ∀ n u v, Integrable (G n u v) μ) :
    (∫ d, ∑ n ∈ Finset.range N, heatWords (l n) (F n) (fun u v => G n u v d) ∂μ) =
      ∑ n ∈ Finset.range N, heatWords (l n) (F n) (fun u v => ∫ d, G n u v d ∂μ) := by
  unfold heatWords heatRow
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [integral_const_mul]
    exact fun u _ => (h n u _).const_mul _
  exact fun n _ => integrable_finsetSum _ (fun u _ => (h n u _).const_mul _)

theorem heatWork_word_integral (N : ℕ) :
    (∫ d : Gap, heatCappedWork (2*d.val) N ∂μ) =
      ∑ n ∈ Finset.range N, heatWords n (heatLive 0 n) (fun u _ => wordProb μ n u) := by
  simp_rw [heat_work_words]
  exact integrate_heat_words μ N id (heatLive 0) (fun n u _ => wordMass n u)
    (fun n u _ => integrable_wordMass μ n u)

theorem heatSecond_word_integral (N : ℕ) :
    (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ) =
      ∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
        (fun u v => wordProb μ (n+1) u * heatPay (n+1) u v ^ 2) := by
  simp_rw [heat_second_words]
  rw [integrate_heat_words μ N (·+1) (heatStop 0)
    (fun n u v d => wordMass (n+1) u d * heatPay (n+1) u v ^ 2)
    (fun n u v => (integrable_wordMass μ (n+1) u).mul_const _)]
  simp only [integral_mul_const, wordProb]

theorem heatMean_word_integral {h : Gap → ℝ} {M : ℝ}
    (hm : Measurable h) (hb : ∀ d, |h d| ≤ M) (N : ℕ) :
    (∫ d : Gap, heatCappedMean (2*d.val) N * h d ∂μ) =
      ∑ n ∈ Finset.range N, heatWords (n+1) (heatStop 0 n)
        (fun u v => (∫ d, wordSigned (n+1) u d * h d ∂μ) * heatPay (n+1) u v) := by
  have hi (n u : ℕ) : Integrable (fun d => wordSigned n u d * h d) μ := by
    apply ((integrable_wordMass μ n u).mul_const M).mono'
    · unfold wordSigned
      fun_prop
    filter_upwards [] with d
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (word_bounds n u d).1 (hb d) (abs_nonneg _) (wordMass_nonneg n u d)
  simp_rw [heat_mean_words]
  rw [integrate_heat_words μ N (·+1) (heatStop 0)
    (fun n u v d => wordSigned (n+1) u d * h d * heatPay (n+1) u v)
    (fun n u v => (hi (n+1) u).mul_const _)]
  simp only [integral_mul_const]

/-- Every capped heat procedure is priced by the supremum over deterministic
finite trees, including its randomized stopping and its zero payment for
paths surviving the cap. -/
theorem heat_finite_pairing (h : Gap → ℝ) (hm : Measurable h) (hb : ∃ M, ∀ d, |h d| ≤ M)
    (N : ℕ) (c : ℝ) :
    2*c*(∫ d : Gap, heatCappedMean (2*d.val) N * h d ∂μ) ≤
      oneCoinJ μ h * (∫ d : Gap, heatCappedWork (2*d.val) N ∂μ) +
      c^2 * (∫ d : Gap, heatCappedSecond (2*d.val) N ∂μ) := by
  obtain ⟨M,hM⟩ := hb
  rw [heatMean_word_integral μ hm hM, heatWork_word_integral, heatSecond_word_integral]
  exact heatWords_dual μ hM N c

/-- A finite inverse gap moment suffices for finiteness of the unrestricted
one-coin dual. No finite-support assumption is needed. -/
theorem oneCoinDual_lt_top (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    oneCoinDual μ < ⊤ :=
  oneCoinDual_lt_top_of_heat μ hI (heat_finite_pairing μ)

end ThresholdHC.SharpConstants
end
