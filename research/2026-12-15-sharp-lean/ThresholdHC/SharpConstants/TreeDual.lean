import ThresholdHC.StoppingProgram.Bellman
import ThresholdHC.Tier6.HardPairModel

/-! The dual objective in Sections 2 and 8, over all ordered, deterministic
bounded stopping trees. Each coefficient refers to a *specific word*, so no
binomial factor appears. The root is forced to flip. A null word contributes
zero to the reward. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThresholdHC.SharpConstants
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

/-- Fair-sign probability of one word at a fixed gap. -/
def wordMass (n k : ℕ) (d : Gap) : ℝ :=
  ((1/2+(d:ℝ))^k * (1/2-(d:ℝ))^(n-k) +
   (1/2-(d:ℝ))^k * (1/2+(d:ℝ))^(n-k))/2

/-- Signed fair-sign probability of the same word. -/
def wordSigned (n k : ℕ) (d : Gap) : ℝ :=
  ((1/2+(d:ℝ))^k * (1/2-(d:ℝ))^(n-k) -
   (1/2-(d:ℝ))^k * (1/2+(d:ℝ))^(n-k))/2

def wordProb (μ : Measure Gap) (n k : ℕ) : ℝ := ∫ d, wordMass n k d ∂μ

/-- Word probability multiplied by the squared posterior of S h(D). -/
def wordReward (μ : Measure Gap) (h : Gap → ℝ) (n k : ℕ) : ℝ :=
  (∫ d, wordSigned n k d * h d ∂μ)^2 / wordProb μ n k

/-- The supremum over all finite depths and all trees at each depth. -/
def oneCoinJ (μ : Measure Gap) (h : Gap → ℝ) : ℝ :=
  ⨆ t : (N : ℕ) × (StopTree N × StopTree N),
    rootInformation (wordReward μ h) t.1 t.2 / rootWork (wordProb μ) t.1 t.2

/-- Extended values allow this definition even for gap laws with infinite
inverse moment. Zero functions contribute zero by the convention 0/0 = 0. -/
def oneCoinDual (μ : Measure Gap) : ℝ≥0∞ :=
  ⨆ h : {h : Gap → ℝ // Measurable h ∧ ∃ M : ℝ, ∀ d, |h d| ≤ M},
    ENNReal.ofReal ((∫ d, h.val d ∂μ)^2) / (4 * ENNReal.ofReal (oneCoinJ μ h.val))

theorem word_bounds (n k : ℕ) (d : Gap) :
    |wordSigned n k d| ≤ wordMass n k d ∧ wordMass n k d ≤ 1 := by
  have hp := d.property.1
  have hm := d.property.2
  have h₁ : 0 ≤ 1/2 + (d:ℝ) := by linarith
  have h₂ : 0 ≤ 1/2 - (d:ℝ) := by linarith
  have h₃ : 1/2 + (d:ℝ) ≤ 1 := by linarith
  have h₄ : 1/2 - (d:ℝ) ≤ 1 := by linarith
  have ha := (mul_le_of_le_one_left (pow_nonneg h₂ (n-k))
    (pow_le_one₀ h₁ h₃ (n := k))).trans (pow_le_one₀ h₂ h₄)
  have hb := (mul_le_of_le_one_left (pow_nonneg h₁ (n-k))
    (pow_le_one₀ h₂ h₄ (n := k))).trans (pow_le_one₀ h₁ h₃)
  have hc := mul_nonneg (pow_nonneg h₁ k) (pow_nonneg h₂ (n-k))
  have hd := mul_nonneg (pow_nonneg h₂ k) (pow_nonneg h₁ (n-k))
  unfold wordSigned wordMass
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

theorem wordMass_nonneg (n k : ℕ) (d : Gap) : 0 ≤ wordMass n k d :=
  (abs_nonneg _).trans (word_bounds n k d).1

theorem word_children (n k : ℕ) (hk : k ≤ n) (d : Gap) :
    wordMass (n+1) k d = (wordMass n k d - 2*(d:ℝ)*wordSigned n k d)/2 ∧
    wordMass (n+1) (k+1) d = (wordMass n k d + 2*(d:ℝ)*wordSigned n k d)/2 ∧
    wordSigned (n+1) k d = (wordSigned n k d - 2*(d:ℝ)*wordMass n k d)/2 ∧
    wordSigned (n+1) (k+1) d = (wordSigned n k d + 2*(d:ℝ)*wordMass n k d)/2 := by
  have he : n+1-k = n-k+1 := by omega
  simp only [wordMass, wordSigned, he, Nat.add_sub_add_right, pow_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem integrable_wordMass (n k : ℕ) : Integrable (wordMass n k) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · unfold wordMass
    fun_prop
  · filter_upwards [] with d
    rw [Real.norm_of_nonneg (wordMass_nonneg _ _ _)]
    exact (word_bounds _ _ _).2

omit [IsProbabilityMeasure μ] in
theorem wordProb_nonneg (n k : ℕ) : 0 ≤ wordProb μ n k :=
  integral_nonneg (wordMass_nonneg n k)

theorem wordProb_children (n k : ℕ) (hk : k ≤ n) :
    wordProb μ (n+1) k + wordProb μ (n+1) (k+1) = wordProb μ n k := by
  unfold wordProb
  rw [← integral_add (integrable_wordMass μ _ _) (integrable_wordMass μ _ _)]
  apply integral_congr_ae
  filter_upwards [] with d
  rw [(word_children n k hk d).1, (word_children n k hk d).2.1]
  ring

theorem wordProb_root : wordProb μ 0 0 = 1 := by
  simp [wordProb, wordMass]

theorem wordReward_le {h : Gap → ℝ} {M : ℝ} (hb : ∀ d, |h d| ≤ M) (n k : ℕ) :
    wordReward μ h n k ≤ M^2 * wordProb μ n k := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb ⟨1/2, by norm_num⟩)
  have h₁ : |∫ d, wordSigned n k d * h d ∂μ| ≤ M * wordProb μ n k := by
    rw [← Real.norm_eq_abs, wordProb, ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((integrable_wordMass μ n k).const_mul M)
    filter_upwards [] with d
    rw [Real.norm_eq_abs,abs_mul,mul_comm M]
    exact mul_le_mul (word_bounds n k d).1 (hb d) (abs_nonneg _) (wordMass_nonneg _ _ _)
  have hp := wordProb_nonneg μ n k
  unfold wordReward
  rcases hp.eq_or_lt with he|hl
  · simp [← he]
  · apply (div_le_iff₀ hl).mpr
    convert sq_le_sq.mpr (h₁.trans (le_abs_self _)) using 1
    ring

theorem rootWork_pos (N : ℕ) (t : StopTree N × StopTree N) :
    0 < rootWork (wordProb μ) N t :=
  lt_of_lt_of_le zero_lt_one (rootWork_bounds _ (wordProb_nonneg μ)
    (wordProb_children μ) (wordProb_root μ) N t).1

theorem oneCoinJ_ge {h : Gap → ℝ} {M : ℝ} (hb : ∀ d, |h d| ≤ M)
    (N : ℕ) (t : StopTree N × StopTree N) :
    rootInformation (wordReward μ h) N t / rootWork (wordProb μ) N t ≤ oneCoinJ μ h := by
  let : Nonempty ((N : ℕ) × (StopTree N × StopTree N)) := ⟨⟨N,t⟩⟩
  have aux (l n k : ℕ) (hk : k ≤ n) (a : StopTree l) :
      treeInformation (wordReward μ h) l n k a ≤ M^2 * wordProb μ n k := by
    induction l generalizing n k with
    | zero => exact wordReward_le μ hb n k
    | succ l ih =>
      cases a with
      | none => exact wordReward_le μ hb n k
      | some a =>
        have e := add_le_add (ih (n+1) k (by omega) a.1) (ih (n+1) (k+1) (by omega) a.2)
        rw [← mul_add, wordProb_children μ n k hk] at e
        exact e
  apply le_ciSup (f := fun t : (N : ℕ) × (StopTree N × StopTree N) =>
    rootInformation (wordReward μ h) t.1 t.2 / rootWork (wordProb μ) t.1 t.2) _ ⟨N,t⟩
  use M^2
  rintro _ ⟨⟨l,a⟩,rfl⟩
  apply (div_le_iff₀ (rootWork_pos μ l a)).mpr
  have e := add_le_add (aux l 1 0 (by omega) a.1) (aux l 1 1 (by omega) a.2)
  rw [← mul_add, wordProb_children μ 0 0 le_rfl, wordProb_root] at e
  exact e.trans (mul_le_mul_of_nonneg_left (rootWork_bounds _ (wordProb_nonneg μ)
    (wordProb_children μ) (wordProb_root μ) l a).1 (sq_nonneg _))

/-- The deterministic one-flip tree. -/
theorem oneCoinJ_one_flip {h : Gap → ℝ} {M : ℝ} (hb : ∀ d, |h d| ≤ M) :
    4 * (∫ d : Gap, (d:ℝ) * h d ∂μ)^2 ≤ oneCoinJ μ h := by
  have H := oneCoinJ_ge μ hb 0 ((), ())
  have hp : ∀ d : Gap, wordMass 1 0 d = 1/2 := by intro; simp [wordMass]
  have hq : ∀ d : Gap, wordMass 1 1 d = 1/2 := by intro; simp [wordMass]
  have hs : ∀ d : Gap, wordSigned 1 0 d = -(d:ℝ) := by intro; simp [wordSigned]; ring
  have ht : ∀ d : Gap, wordSigned 1 1 d = (d:ℝ) := by intro; simp [wordSigned]
  simp only [rootInformation, rootWork, treeInformation, treeWork, wordReward,
    wordProb, hp, hq, hs, ht, neg_mul, integral_neg, integral_const, probReal_univ,
    one_smul] at H
  linarith

end ThresholdHC.SharpConstants
end

/-! A dual bound for Section 8. At a known gap the conditional posterior has
an information increment bounded by x²(1-M²). This strengthened increment
pays for a perturbation of the truncated reciprocal direction on every tree
that continues past the first flip. -/

noncomputable section
open MeasureTheory
namespace ThresholdHC.SharpConstants
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

/-- An unnormalized version of the revealed-gap posterior update. Applies at
all endpoints, including null children of deterministic coins. -/
theorem oracle_posterior_step {p s x : ℝ} (hs : |s| ≤ p) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    ((s-x*p)/2)^2 / ((p-x*s)/2) + ((s+x*p)/2)^2 / ((p+x*s)/2)
      ≤ (1-x^2)*(s^2/p) + x^2*p := by
  have hp := (abs_nonneg _).trans hs
  rcases hp.eq_or_lt with he|hp
  · have h : s = 0 := abs_nonpos_iff.mp (hs.trans he.ge)
    simp [← he,h]
  rcases h1.eq_or_lt with he|h1
  · subst x
    have H (a : ℝ) : a^2/a = a := by
      by_cases ha : a = 0
      · simp [ha]
      · field_simp
    rw [one_mul,one_mul,show (s-p)/2 = -((p-s)/2) by ring, neg_sq, add_comm s p, H, H]
    exact le_of_eq (by ring)
  have hy : |x*s| < p := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_left hs hx).trans_lt (mul_lt_of_lt_one_left hp h1)
  have ha : 0 < p-x*s := sub_pos.mpr (abs_lt.mp hy).2
  have hb : 0 < p+x*s := by linarith [(abs_lt.mp hy).1]
  have hc : 0 ≤ 1-x^2 := sub_nonneg.mpr (pow_le_one₀ hx h1.le)
  have hd : 0 ≤ p^2-s^2 := sub_nonneg.mpr (sq_le_sq.mpr (hs.trans (le_abs_self _)))
  apply sub_nonneg.mp
  rw [show (1-x^2)*(s^2/p) + x^2*p -
      (((s-x*p)/2)^2 / ((p-x*s)/2) + ((s+x*p)/2)^2 / ((p+x*s)/2)) =
      (s^2*x^2*(1-x^2)*(p^2-s^2))/(p*(p-x*s)*(p+x*s)) by field_simp; ring]
  positivity

/-- Conditional revealed-gap reward plus a reserve large enough for
directions h satisfying h² ≤ g²+4d². -/
def oraclePotential (g : Gap → ℝ) (n k : ℕ) (d : Gap) : ℝ :=
  g d ^ 2 * (wordSigned n k d ^ 2 / wordMass n k d) + 4*(d:ℝ)^2 * wordMass n k d

theorem word_perspective_bound (n k : ℕ) (d : Gap) :
    wordSigned n k d ^ 2 / wordMass n k d ≤ wordMass n k d := by
  rcases (wordMass_nonneg n k d).eq_or_lt with he|hl
  · simp [← he]
  · rw [div_le_iff₀ hl, ← sq]
    exact sq_le_sq.mpr ((word_bounds n k d).1.trans (le_abs_self _))

theorem integrable_oraclePotential (μ : Measure Gap) [IsProbabilityMeasure μ]
    {g : Gap → ℝ} {M : ℝ} (hg : Measurable g) (hb : ∀ d, |g d| ≤ M) (n k : ℕ) :
    Integrable (oraclePotential g n k) μ := by
  apply (integrable_const (M^2 + 1)).mono'
  · unfold oraclePotential wordSigned wordMass
    fun_prop
  · filter_upwards [] with d
    unfold oraclePotential
    have hp := wordMass_nonneg n k d
    have hq := (word_bounds n k d).2
    have hr := word_perspective_bound n k d
    have h₁ : g d ^ 2 ≤ M^2 := sq_le_sq.mpr ((hb d).trans (le_abs_self _))
    have h₂ : 4*(d:ℝ)^2 ≤ 1 := by nlinarith [d.property.1,d.property.2]
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add (by simpa using mul_le_mul h₁ (hr.trans hq) (by positivity) (sq_nonneg _))
      ((mul_le_of_le_one_left hp h₂).trans hq)

theorem oraclePotential_step {g : Gap → ℝ} (n k : ℕ) (hk : k ≤ n) (d : Gap)
    (hg : 0 ≤ g d) (hu : (d:ℝ) * g d ≤ 1) :
    oraclePotential g (n+1) k d + oraclePotential g (n+1) (k+1) d ≤
    (1-(2*(d:ℝ))^2) * (g d ^ 2 * (wordSigned n k d ^ 2 / wordMass n k d)) +
      4*(d:ℝ)^2 * wordMass n k d + 4*wordMass n k d := by
  have h := oracle_posterior_step (x := 2*(d:ℝ)) (word_bounds n k d).1
    (by linarith [d.property.1]) (by linarith [d.property.2])
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (g d))
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2)
    (mul_nonneg d.property.1.le hg) hu) (wordMass_nonneg n k d)
  obtain ⟨hl,hr,sl,sr⟩ := word_children n k hk d
  unfold oraclePotential
  rw [hl,hr,sl,sr]
  linarith only [h₁,h₂]

theorem oraclePotential_grows {g : Gap → ℝ} (n k : ℕ) (hk : k ≤ n) (d : Gap)
    (hg : 0 ≤ g d) (hu : (d:ℝ) * g d ≤ 1) :
    oraclePotential g (n+1) k d + oraclePotential g (n+1) (k+1) d ≤
    oraclePotential g n k d + 4*wordMass n k d := by
  apply (oraclePotential_step n k hk d hg hu).trans
  unfold oraclePotential
  have hp := wordMass_nonneg n k d
  exact add_le_add_left (add_le_add_left
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ (sq_nonneg _))) _) _

theorem oraclePotential_second {g : Gap → ℝ} (k : ℕ) (hk : k ≤ 1) (d : Gap)
    (hg : 0 ≤ g d) (hu : (d:ℝ) * g d ≤ 1) :
    oraclePotential g 2 k d + oraclePotential g 2 (k+1) d ≤ 2 + 4*wordMass 1 k d := by
  apply (oraclePotential_step 1 k hk d hg hu).trans
  have hm : wordMass 1 k d = 1/2 := by interval_cases k <;> norm_num [wordMass]
  have hs : wordSigned 1 k d ^ 2 = (d:ℝ)^2 := by
    interval_cases k <;> norm_num [wordSigned]; ring
  have hx : 0 ≤ 1-(2*(d:ℝ))^2 := by nlinarith [d.property.1,d.property.2]
  have ht := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (n := 2) (mul_nonneg d.property.1.le hg) hu) hx
  rw [hm,hs]
  nlinarith only [ht,sq_nonneg (d:ℝ)]

theorem wordReward_le_oraclePotential (μ : Measure Gap) [IsProbabilityMeasure μ]
    {g h : Gap → ℝ} {M : ℝ} (hg : Measurable g) (hb : ∀ d, |g d| ≤ M)
    (hh : Integrable h μ) (hc : ∀ d, h d ^ 2 ≤ g d ^ 2 + 4*(d:ℝ)^2) (n k : ℕ) :
    wordReward μ h n k ≤ ∫ d, oraclePotential g n k d ∂μ := by
  have hi : Integrable (fun d => wordSigned n k d * h d) μ := by
    apply hh.norm.mono'
    · apply AEStronglyMeasurable.mul _ hh.aestronglyMeasurable
      unfold wordSigned
      fun_prop
    · filter_upwards [] with d
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) ((word_bounds n k d).1.trans (word_bounds n k d).2)
  have H (c : ℝ) : 2*c*(∫ d, wordSigned n k d * h d ∂μ) - c^2*wordProb μ n k ≤
      ∫ d, oraclePotential g n k d ∂μ := by
    rw [wordProb,← integral_const_mul,← integral_const_mul,← integral_sub
      (hi.const_mul _) ((integrable_wordMass μ n k).const_mul _)]
    apply integral_mono ((hi.const_mul _).sub ((integrable_wordMass μ n k).const_mul _))
      (integrable_oraclePotential μ hg hb n k)
    intro d
    simp only [Pi.sub_apply]
    unfold oraclePotential
    have hp := wordMass_nonneg n k d
    have hv := word_perspective_bound n k d
    calc
      _ ≤ h d ^ 2 * (wordSigned n k d ^ 2 / wordMass n k d) := by
        rcases hp.eq_or_lt with he|hl
        · have hz := abs_nonpos_iff.mp ((word_bounds n k d).1.trans he.ge)
          simp [← he,hz]
        rw [← mul_div_assoc,le_div_iff₀ hl]
        nlinarith only [sq_nonneg (c * wordMass n k d - h d * wordSigned n k d)]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right (hc d)
          (div_nonneg (sq_nonneg (wordSigned n k d)) hp)
        have h₂ := mul_le_mul_of_nonneg_left hv (sq_nonneg (d:ℝ))
        linarith only [h₁,h₂]
  unfold wordReward
  by_cases he : wordProb μ n k = 0
  · simpa [he] using H 0
  convert H ((∫ d, wordSigned n k d * h d ∂μ) / wordProb μ n k) using 1
  field_simp
  ring

/-- A sufficient condition for the *unrestricted* tree supremum to be at most
four. Continuing on either first outcome allows a reserve of 4d². At a stop
on that outcome one only needs the integral first-moment condition. -/
theorem oneCoinJ_le_four (μ : Measure Gap) [IsProbabilityMeasure μ]
    {g h : Gap → ℝ} {M : ℝ} (hg : Measurable g) (hb : ∀ d, |g d| ≤ M)
    (h₀ : ∀ d, 0 ≤ g d) (hu : ∀ d : Gap, (d:ℝ) * g d ≤ 1) (hh : Integrable h μ)
    (hc : ∀ d, h d ^ 2 ≤ g d ^ 2 + 4*(d:ℝ)^2)
    (hf : |∫ d, (d:ℝ) * h d ∂μ| ≤ 1) : oneCoinJ μ h ≤ 4 := by
  let V (n k : ℕ) := ∫ d, oraclePotential g n k d ∂μ
  have iv := integrable_oraclePotential μ hg hb
  have step (n k : ℕ) (hk : k ≤ n) : V (n+1) k + V (n+1) (k+1) ≤
      V n k + 4 * wordProb μ n k := by
    unfold V wordProb
    rw [← integral_add (iv _ _) (iv _ _), ← integral_const_mul,
      ← integral_add (iv _ _) ((integrable_wordMass μ n k).const_mul _)]
    exact integral_mono ((iv _ _).add (iv _ _))
      ((iv n k).add ((integrable_wordMass μ n k).const_mul _))
      (fun d => oraclePotential_grows n k hk d (h₀ d) (hu d))
  have second (k : ℕ) (hk : k ≤ 1) : V 2 k + V 2 (k+1) ≤ 2 + 4 * wordProb μ 1 k := by
    have H := integral_mono ((iv 2 k).add (iv 2 (k+1)))
      ((integrable_const (2:ℝ)).add ((integrable_wordMass μ 1 k).const_mul 4))
      (fun d => oraclePotential_second k hk d (h₀ d) (hu d))
    simp only [Pi.add_apply] at H
    rw [integral_add (iv _ _) (iv _ _),
      integral_add (integrable_const _) ((integrable_wordMass μ 1 k).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at H
    exact H
  have first (k : ℕ) (hk : k ≤ 1) : wordReward μ h 1 k ≤ 2 := by
    have hm : ∀ d, wordMass 1 k d = 1/2 := by
      intro d; interval_cases k <;> norm_num [wordMass]
    have hi := pow_le_one₀ (n := 2) (abs_nonneg _) hf
    rw [sq_abs] at hi
    have hs : (∀ d, wordSigned 1 k d = -(d:ℝ)) ∨ (∀ d, wordSigned 1 k d = (d:ℝ)) := by
      interval_cases k
      · left; intro; norm_num [wordSigned]; ring
      · right; intro; norm_num [wordSigned]
    rcases hs with hs|hs <;>
      simp only [wordReward, wordProb, hm, hs, neg_mul, integral_neg, integral_const,
        probReal_univ, one_smul] <;> linarith
  have subtree (l n k : ℕ) (hk : k ≤ n) (a : StopTree l) :
      treeInformation (wordReward μ h) l n k a ≤ V n k + 4*treeWork (wordProb μ) l n k a := by
    induction l generalizing n k with
    | zero =>
      simp only [treeWork, treeInformation, mul_zero, add_zero]
      exact wordReward_le_oraclePotential μ hg hb hh hc n k
    | succ l ih =>
      cases a with
      | none =>
        simp only [treeWork, treeInformation, mul_zero, add_zero]
        exact wordReward_le_oraclePotential μ hg hb hh hc n k
      | some a =>
        change treeInformation _ l _ _ a.1 + treeInformation _ l _ _ a.2 ≤
          V n k + 4 * (wordProb μ n k + treeWork _ l _ _ a.1 + treeWork _ l _ _ a.2)
        linarith only [step n k hk, ih (n+1) k (by omega) a.1, ih (n+1) (k+1) (by omega) a.2]
  have branch (l k : ℕ) (hk : k ≤ 1) (a : StopTree l) :
      treeInformation (wordReward μ h) l 1 k a ≤ 2 + 4*treeWork (wordProb μ) l 1 k a := by
    cases l with
    | zero => simpa [treeWork,treeInformation] using first k hk
    | succ l =>
      cases a with
      | none => simpa [treeWork,treeInformation] using first k hk
      | some a =>
        change treeInformation _ l _ _ a.1 + treeInformation _ l _ _ a.2 ≤
          2 + 4 * (wordProb μ 1 k + treeWork _ l _ _ a.1 + treeWork _ l _ _ a.2)
        linarith only [second k hk, subtree l 2 k (by omega) a.1, subtree l 2 (k+1) (by omega) a.2]
  let : Nonempty ((N : ℕ) × (StopTree N × StopTree N)) := ⟨⟨0,(),()⟩⟩
  apply ciSup_le
  rintro ⟨l,a⟩
  apply (div_le_iff₀ (rootWork_pos μ l a)).mpr
  change rootInformation _ l a ≤ 4 * rootWork _ l a
  unfold rootInformation rootWork
  linarith only [branch l 0 (by omega) a.1, branch l 1 le_rfl a.2]

end ThresholdHC.SharpConstants
end

/-! Strict comparison with the oracle constant, directly from the dual.
For a non-point-mass law take a truncated reciprocal g and add
f(d) = d³(E[D⁵] − d E[D⁴]). Its pairing with d is zero, the pairing with one
is strictly positive, and the reserve in the posterior bound covers its
square and cross terms. No existence of an optimal rule is needed. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace ThresholdHC.SharpConstants
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- A nonzero perturbation preserving the first-flip pairing. -/
theorem exists_oracle_perturbation (hn : ∀ d, μ ≠ Measure.dirac d) :
    ∃ f : Gap → ℝ, Measurable f ∧ (∀ d, |f d| ≤ (d:ℝ)^3) ∧ Integrable f μ ∧
      Integrable (fun d : Gap => (d:ℝ) * f d) μ ∧ (∫ d : Gap, (d:ℝ) * f d ∂μ) = 0 ∧
      0 < ∫ d, f d ∂μ := by
  let m := ∫ d : Gap, (d:ℝ)^4 ∂μ
  let b := ∫ d : Gap, (d:ℝ)^5 ∂μ
  let f (d : Gap) := (d:ℝ)^3 * (b - m * (d:ℝ))
  have hi (n : ℕ) : Integrable (fun d : Gap => (d:ℝ)^n) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [] with d
    rw [Real.norm_of_nonneg (pow_nonneg d.property.1.le _)]
    exact pow_le_one₀ d.property.1.le (by linarith [d.property.2])
  have hu (n : ℕ) : (∫ d : Gap, (d:ℝ)^n ∂μ) ≤ 1 := by
    simpa using integral_mono (hi n) (integrable_const (1:ℝ))
      (fun d => pow_le_one₀ d.property.1.le (by linarith [d.property.2]))
  have h₀ : 0 ≤ m := integral_nonneg (fun d => pow_nonneg d.property.1.le _)
  have hm : 0 < m := by
    apply h₀.lt_of_ne
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun d : Gap => pow_nonneg d.property.1.le 4) (hi 4)).mp he.symm
    obtain ⟨d,hd⟩ := hz.exists
    exact (pow_pos d.property.1 4).ne' hd
  have hb : 0 ≤ b := integral_nonneg (fun d => pow_nonneg d.property.1.le _)
  have hf (d : Gap) : |f d| ≤ (d:ℝ)^3 := by
    unfold f
    rw [abs_mul, abs_of_nonneg (pow_nonneg d.property.1.le 3)]
    apply mul_le_of_le_one_right (pow_nonneg d.property.1.le _)
    have h₁ : m * (d:ℝ) ≤ 1 :=
      (mul_le_of_le_one_left d.property.1.le (hu 4)).trans (by linarith [d.property.2])
    exact abs_le.mpr ⟨by linarith, sub_le_iff_le_add.mpr
      ((hu 5).trans (le_add_of_nonneg_right (mul_nonneg h₀ d.property.1.le)))⟩
  have hmf : Measurable f := by unfold f; fun_prop
  have hif : Integrable f μ := (hi 3).mono' hmf.aestronglyMeasurable
    (ae_of_all μ (fun d => by rw [Real.norm_eq_abs]; exact hf d))
  have hed : (fun d : Gap => (d:ℝ) * f d) = fun d : Gap => b*(d:ℝ)^4 - m*(d:ℝ)^5 := by
    funext d; unfold f; ring
  have hid : Integrable (fun d : Gap => (d:ℝ) * f d) μ := by
    rw [hed]
    exact ((hi 4).const_mul b).sub ((hi 5).const_mul m)
  have hzd : (∫ d : Gap, (d:ℝ) * f d ∂μ) = 0 := by
    rw [hed, integral_sub ((hi 4).const_mul _) ((hi 5).const_mul _),
      integral_const_mul, integral_const_mul]
    change b*m - m*b = 0
    ring
  refine ⟨f,hmf,hf,hif,hid,hzd,?_⟩
  by_contra! hle
  have hiq := (hif.const_mul b).sub (hid.const_mul m)
  have hp (d : Gap) : 0 ≤ b * f d - m * ((d:ℝ) * f d) := by
    have hy := mul_nonneg (pow_nonneg d.property.1.le 3) (sq_nonneg (b - m*(d:ℝ)))
    unfold f
    linarith only [hy]
  have hz : (∫ d, b * f d - m * ((d:ℝ) * f d) ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hp)
    rw [integral_sub (hif.const_mul _) (hid.const_mul _), integral_const_mul,
      integral_const_mul, hzd, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hb hle
  have hae : ∀ᵐ d : Gap ∂μ, b = m*(d:ℝ) := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hp hiq).mp hz] with d hd
    change b * f d - m * ((d:ℝ) * f d) = 0 at hd
    unfold f at hd
    have hs : (d:ℝ)^3 * (b - m*(d:ℝ))^2 = 0 := by linarith only [hd]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hs).resolve_left (pow_pos d.property.1 3).ne'))
  obtain ⟨d₀,he⟩ := hae.exists
  have heq : (id : Gap → Gap) =ᵐ[μ] (fun _ => d₀) := by
    filter_upwards [hae] with d hd
    exact Subtype.ext (mul_left_cancel₀ hm.ne' (hd.symm.trans he))
  apply hn d₀
  simpa using Measure.map_congr heq

theorem exists_strict_oracle_direction (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)
    (hn : ∀ d, μ ≠ Measure.dirac d) :
    ∃ h : Gap → ℝ, Measurable h ∧ (∃ M, ∀ d, |h d| ≤ M) ∧
      (∫ d : Gap, (d:ℝ)⁻¹ ∂μ) < (∫ d, h d ∂μ) ∧ oneCoinJ μ h ≤ 4 := by
  obtain ⟨f,hfm,hfb,hfi,hdi,hdz,hp⟩ := exists_oracle_perturbation μ hn
  let g (n : ℕ) (d : Gap) := min (n:ℝ) (d:ℝ)⁻¹
  have hm (n : ℕ) : Measurable (g n) := measurable_const.min measurable_subtype_coe.inv
  have hg (n : ℕ) (d : Gap) : 0 ≤ g n d :=
    le_min (Nat.cast_nonneg _) (inv_nonneg.mpr d.property.1.le)
  have hu (n : ℕ) (d : Gap) : |g n d| ≤ (d:ℝ)⁻¹ := by
    rw [abs_of_nonneg (hg _ _)]
    exact min_le_right _ _
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := g) (f := fun d : Gap => (d:ℝ)⁻¹) (fun d : Gap => (d:ℝ)⁻¹)
    (fun n => (hm n).aestronglyMeasurable) hI
    (fun n => ae_of_all _ (fun d => by rw [Real.norm_eq_abs]; exact hu n d))
    (ae_of_all _ (fun d => by
      obtain ⟨N,hN⟩ := exists_nat_gt ((d:ℝ)⁻¹)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn'
      exact (min_eq_right (hN.le.trans (Nat.cast_le.mpr hn'))).symm))
  obtain ⟨n,hg'⟩ := (ht.eventually (lt_mem_nhds
    (sub_lt_self (∫ d : Gap, (d:ℝ)⁻¹ ∂μ) hp))).exists
  have hgi := hI.mono' (hm n).aestronglyMeasurable
    (ae_of_all μ (fun d => by rw [Real.norm_eq_abs]; exact hu n d))
  have hbg (d : Gap) : |g n d| ≤ n := by
    rw [abs_of_nonneg (hg _ _)]
    exact min_le_left _ _
  have h₁ (d : Gap) : (d:ℝ) * g n d ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hu n d)) d.property.1.le).trans
      (mul_inv_cancel₀ d.property.1.ne').le
  refine ⟨fun d => g n d + f d, (hm n).add hfm, ⟨n+1, fun d => ?_⟩, ?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add (hbg d) ((hfb d).trans
      (pow_le_one₀ d.property.1.le (by linarith [d.property.2]))))
  · rw [integral_add hgi hfi]
    exact sub_lt_iff_lt_add.mp hg'
  apply oneCoinJ_le_four μ (h := fun d => g n d + f d) (hm n) hbg (hg n) h₁ (hgi.add hfi)
  · intro d
    have hd := d.property.1
    have hl := d.property.2
    have h₂ : g n d * f d ≤ (d:ℝ)^2 := by
      calc
        _ ≤ g n d * (d:ℝ)^3 := mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hfb d)) (hg n d)
        _ = ((d:ℝ) * g n d) * (d:ℝ)^2 := by ring
        _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (h₁ d)
    have h₃ : f d ^ 2 ≤ (d:ℝ)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_pos hd]
      exact (hfb d).trans (pow_le_of_le_one hd.le (by linarith) (by norm_num : (3:ℕ) ≠ 0))
    nlinarith only [h₂,h₃,sq_nonneg (d:ℝ)]
  · have hid : Integrable (fun d : Gap => (d:ℝ) * g n d) μ := by
      apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      filter_upwards [] with d
      rw [Real.norm_of_nonneg (mul_nonneg d.property.1.le (hg n d))]
      exact h₁ d
    simp_rw [mul_add]
    rw [integral_add hid hdi, hdz, add_zero,
      abs_of_nonneg (integral_nonneg (fun d => mul_nonneg d.property.1.le (hg n d)))]
    simpa using integral_mono hid (integrable_const (1:ℝ)) h₁

omit [IsProbabilityMeasure μ] in
theorem oneCoinDual_ge_four {h : Gap → ℝ} (hm : Measurable h)
    (hb : ∃ M, ∀ d, |h d| ≤ M) (hj : oneCoinJ μ h ≤ 4) :
    ENNReal.ofReal ((∫ d, h d ∂μ)^2 / 16) ≤ oneCoinDual μ := by
  apply le_trans _ (le_iSup (fun h : {h : Gap → ℝ // Measurable h ∧ ∃ M : ℝ, ∀ d, |h d| ≤ M} =>
    ENNReal.ofReal ((∫ d, h.val d ∂μ)^2) / (4 * ENNReal.ofReal (oneCoinJ μ h.val))) ⟨h,hm,hb⟩)
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  apply ENNReal.div_le_div le_rfl
  change 4 * ENNReal.ofReal (oneCoinJ μ h) ≤ _
  calc
    _ ≤ 4 * ENNReal.ofReal 4 := mul_le_mul_right (ENNReal.ofReal_le_ofReal hj) _
    _ = _ := by norm_num

/-- Strict comparison from the tree dual alone, valid for every nonconstant
gap law with finite inverse moment. -/
theorem oneCoinDual_strict (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)
    (hn : ∀ d, μ ≠ Measure.dirac d) :
    ENNReal.ofReal ((∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2 / 16) < oneCoinDual μ := by
  obtain ⟨h,hm,hb,hg,hj⟩ := exists_strict_oracle_direction μ hI hn
  have hp : 0 ≤ ∫ d : Gap, (d:ℝ)⁻¹ ∂μ := integral_nonneg
    (fun d => inv_nonneg.mpr d.property.1.le)
  apply lt_of_lt_of_le _ (oneCoinDual_ge_four μ hm hb hj)
  have he : (∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2/16 < (∫ d, h d ∂μ)^2/16 := by
    nlinarith only [hg,hp]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) he)).mpr he

/-- A point mass attains the benchmark. The deterministic one-flip tree
bounds every direction from above in the dual quotient. -/
theorem oneCoinDual_dirac (a : Gap) :
    oneCoinDual (Measure.dirac a) = ENNReal.ofReal (((a:ℝ)⁻¹)^2/16) := by
  have ha := a.property.1
  apply le_antisymm
  · apply iSup_le
    rintro ⟨h,hm,M,hb⟩
    have hj := oneCoinJ_one_flip (Measure.dirac a) hb
    simp only [integral_dirac] at hj ⊢
    by_cases hz : h a = 0
    · simp [hz]
    apply le_trans (ENNReal.div_le_div le_rfl (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal hj) (4:ℝ≥0∞)))
    rw [show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_eq (by field_simp; ring)
  · let g (d : Gap) := min (a:ℝ)⁻¹ (d:ℝ)⁻¹
    have hm : Measurable g := measurable_const.min measurable_subtype_coe.inv
    have hp (d : Gap) : 0 ≤ g d :=
      le_min (inv_nonneg.mpr ha.le) (inv_nonneg.mpr d.property.1.le)
    have hb (d : Gap) : |g d| ≤ (a:ℝ)⁻¹ := by
      rw [abs_of_nonneg (hp d)]
      exact min_le_left _ _
    have hu (d : Gap) : (d:ℝ) * g d ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) d.property.1.le).trans
        (mul_inv_cancel₀ d.property.1.ne').le
    have hj := oneCoinJ_le_four (Measure.dirac a) hm hb hp hu
      (integrable_dirac (f := g) (by simp)) (fun d => le_add_of_nonneg_right (by positivity))
      (by simp [g, mul_inv_cancel₀ ha.ne'])
    simpa [g] using oneCoinDual_ge_four (Measure.dirac a) hm ⟨_,hb⟩ hj

/-- The oracle comparison and its equality cases. -/
theorem oneCoinDual_oracle (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ENNReal.ofReal ((∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2 / 16) ≤ oneCoinDual μ ∧
    (oneCoinDual μ = ENNReal.ofReal ((∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2 / 16) ↔
      ∃ d, μ = Measure.dirac d) := by
  by_cases hn : ∃ d, μ = Measure.dirac d
  · obtain ⟨d,rfl⟩ := hn
    simp [oneCoinDual_dirac]
  push Not at hn
  have hs := oneCoinDual_strict μ hI hn
  exact ⟨hs.le, fun he => False.elim (hs.ne' he), fun ⟨d,hd⟩ => False.elim (hn d hd)⟩

end ThresholdHC.SharpConstants
end
