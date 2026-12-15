import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Posterior and normalized directional information for an unknown gap

Here x is the positive drift, b is the prior mean of the sign, and s is
the signed balance from previous flips of the current coin. The posterior
is expressed in odds, reflecting the coin for negative balances.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

/-- Posterior sign mean for a nonnegative balance. -/
def adaptPosteriorNat (x b : ℝ) (n : ℕ) :=
  let r := ((1-x)/(1+x))^n
  ((1+b) - (1-b)*r) / ((1+b) + (1-b)*r)

/-- Posterior sign mean for a signed balance, including zero. -/
def adaptPosterior (x b : ℝ) (s : ℤ) :=
  if s < 0 then -adaptPosteriorNat x (-b) s.natAbs else adaptPosteriorNat x b s.natAbs

/-- Fisher information of the next flip along the direction
(drift derivative, sign-mean derivative) = (-L, 1), divided by x². -/
def adaptFisher (x b L : ℝ) (s : ℤ) :=
  let m := adaptPosterior x b s
  (x*(1-m^2)/(1-b^2) - L*(m + x*s*(1-m^2)/(1-x^2)))^2 / (x^2*(1-x^2*m^2))

@[simp] theorem adaptPosterior_zero (x b : ℝ) : adaptPosterior x b 0 = b := by
  simp [adaptPosterior,adaptPosteriorNat]
  ring

theorem adaptPosteriorNat_one {x b : ℝ} (hx : 0 < x) :
    adaptPosteriorNat x b 1 = (b+x)/(1+b*x) := by
  simp only [adaptPosteriorNat,pow_one]
  rw [show (1+b)-(1-b)*((1-x)/(1+x)) = 2*(b+x)/(1+x) by field_simp; ring,
    show (1+b)+(1-b)*((1-x)/(1+x)) = 2*(1+b*x)/(1+x) by field_simp; ring,
    div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by norm_num)]

theorem adaptPosterior_one {x b : ℝ} (hx : 0 < x) :
    adaptPosterior x b 1 = (b+x)/(1+b*x) := by
  simpa only [adaptPosterior,not_lt.mpr (by decide : (0:ℤ) ≤ 1),ite_false,Int.natAbs_one]
    using (adaptPosteriorNat_one (b := b) hx)

theorem adaptPosterior_neg_one {x b : ℝ} (hx : 0 < x) :
    adaptPosterior x b (-1) = -(x-b)/(1-b*x) := by
  change -adaptPosteriorNat x (-b) 1 = _
  rw [adaptPosteriorNat_one hx, neg_mul, ← sub_eq_add_neg, neg_div, add_comm (-b),
    ← sub_eq_add_neg]

private theorem adapt_posterior_quotient {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    |(A-B)/(A+B)| < 1 ∧
    (1+(A-B)/(A+B))/(1-(A-B)/(A+B)) = A/B ∧
    1-((A-B)/(A+B))^2 ≤ 4*B/A := by
  have hp := add_pos ha hb
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hp, div_lt_one hp, abs_lt]
    constructor <;> linarith
  · rw [show 1+(A-B)/(A+B) = (2*A)/(A+B) by field_simp; ring,
      show 1-(A-B)/(A+B) = (2*B)/(A+B) by field_simp; ring,
      div_div_div_cancel_right₀ hp.ne',mul_div_mul_left _ _ (by norm_num)]
  · field_simp
    linarith only [show 0 ≤ A*B^2 by positivity, show 0 ≤ B^3 by positivity]

theorem adaptPosteriorNat_bounds {x b : ℝ} (hx : 0 < x) (hx' : x < 1) (hb : |b| < 1)
    (n : ℕ) :
    let m := adaptPosteriorNat x b n
    |m| < 1 ∧ (1+m)/(1-m) = (1+b)/(1-b)*((1+x)/(1-x))^n ∧
    1-m^2 ≤ 4*(1-b)/(1+b)*((1-x)/(1+x))^n := by
  have h₁ : 0 < 1+b := by linarith [(abs_lt.mp hb).1]
  have h₂ : 0 < 1-b := by linarith [(abs_lt.mp hb).2]
  have h₃ : 0 < 1-x := by linarith
  obtain ⟨ha,he,hu⟩ := adapt_posterior_quotient h₁
    (show 0 < (1-b)*((1-x)/(1+x))^n by positivity)
  refine ⟨ha,he.trans ?_,hu.trans_eq ?_⟩
  · rw [← inv_div (1-x) (1+x),inv_pow, ← div_eq_mul_inv,div_div]
  · ring

theorem adaptPosterior_bounds {x b : ℝ} (hx : 0 < x) (hx' : x < 1) (hb : |b| < 1)
    (s : ℤ) :
    let m := adaptPosterior x b s
    |m| < 1 ∧ (1+m)/(1-m) = (1+b)/(1-b)*((1+x)/(1-x))^s := by
  unfold adaptPosterior
  by_cases hs : s < 0
  · obtain ⟨ha,he,_⟩ := adaptPosteriorNat_bounds hx hx' (b := -b) (by rwa [abs_neg]) s.natAbs
    rw [ite_eq_left hs]
    refine ⟨by rwa [abs_neg],?_⟩
    rw [← sub_eq_add_neg,sub_neg_eq_add,← inv_div,he,sub_neg_eq_add,← sub_eq_add_neg,
      mul_inv,inv_div,← zpow_natCast,← zpow_neg]
    rw [show -(s.natAbs:ℤ) = s by omega]
  · obtain ⟨ha,he,_⟩ := adaptPosteriorNat_bounds hx hx' hb s.natAbs
    rw [ite_eq_right hs]
    refine ⟨ha,he.trans ?_⟩
    rw [← zpow_natCast,show (s.natAbs:ℤ) = s by omega]

/-- Reflection leaves the absolute posterior and the posterior variance unchanged. -/
theorem adaptPosterior_reflect (x b : ℝ) (s : ℤ) :
    ∃ c : ℝ, |c| = |b| ∧ |adaptPosterior x b s| = |adaptPosteriorNat x c s.natAbs| := by
  unfold adaptPosterior
  split
  · exact ⟨-b,abs_neg _,abs_neg _⟩
  · exact ⟨b,rfl,rfl⟩

end ThresholdHC.SharpConstants
end

/-!
# An explicit rectangle of strict information loss

The three central balances are estimated directly. All other balances
satisfy a uniform geometric bound on the posterior variance.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

private theorem adaptFisher_bound {x b l u v A Y D E : ℝ} {s : ℤ}
    (hl : 0 < l) (hxl : l ≤ x) (hxu : x ≤ u) (hu : u < 1)
    (hb : |b| ≤ v) (hv : v < 1) (ha : 0 ≤ A) (hy : Y ≤ 1)
    (hm : |adaptPosterior x b s| ≤ Y)
    (hd : 1 - (adaptPosterior x b s)^2 ≤ D)
    (he : |(s:ℝ)| * (1-(adaptPosterior x b s)^2) ≤ E)
    (hnum : (u*D/(1-v^2) + A*(Y + u*E/(1-u^2)))^2 <
      (24/25) * (l^2*(1-u^2*Y^2))) :
    adaptFisher x b A s < 24/25 := by
  let m := adaptPosterior x b s
  have hx : 0 < x := hl.trans_le hxl
  have hu₀ := hx.trans_le hxu
  have hv₀ := (abs_nonneg b).trans hb
  have hp : 0 < 1-u^2 := by nlinarith
  have hq : 0 < 1-v^2 := by nlinarith
  have hu' := sub_le_sub_left (pow_le_pow_left₀ hx.le hxu 2) 1
  have hv' := sub_le_sub_left (sq_abs b ▸ pow_le_pow_left₀ (abs_nonneg b) hb 2 :
    b^2 ≤ v^2) 1
  have hm₀ : 0 ≤ 1-m^2 := sub_nonneg.mpr (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg m) (hm.trans hy))
  have hm' : m^2 ≤ Y^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hden : 0 < 1-u^2*Y^2 := hp.trans_le (sub_le_sub_left
    (mul_le_of_le_one_right (sq_nonneg u) (pow_le_one₀ ((abs_nonneg _).trans hm) hy)) _)
  have hlo : l^2*(1-u^2*Y^2) ≤ x^2*(1-x^2*m^2) := mul_le_mul
    (pow_le_pow_left₀ hl.le hxl 2) (sub_le_sub_left
      (mul_le_mul (pow_le_pow_left₀ hx.le hxu 2) hm' (sq_nonneg _) (sq_nonneg _)) _)
    hden.le (sq_nonneg _)
  have htop : |x*(1-m^2)/(1-b^2) - A*(m+x*s*(1-m^2)/(1-x^2))| ≤
      u*D/(1-v^2) + A*(Y + u*E/(1-u^2)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (div_nonneg (mul_nonneg hx.le hm₀) (hq.le.trans hv'))]
      exact div_le_div₀ (mul_nonneg hu₀.le (hm₀.trans hd))
        (mul_le_mul hxu hd hm₀ hu₀.le) hq hv'
    · rw [abs_mul, abs_of_nonneg ha]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hm ?_)) ha
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hx, abs_of_nonneg hm₀,
        abs_of_pos (hp.trans_le hu'), mul_assoc]
      have h₀ := mul_nonneg (abs_nonneg (s:ℝ)) hm₀
      exact div_le_div₀ (mul_nonneg hu₀.le (h₀.trans he))
        (mul_le_mul hxu he h₀ hu₀.le) hp hu'
  have hl' : 0 < x^2*(1-x^2*m^2) := (mul_pos (sq_pos_of_pos hl) hden).trans_le hlo
  unfold adaptFisher
  refine (div_lt_iff₀ hl').mpr ?_
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htop 2
  rw [sq_abs] at hsq
  exact hsq.trans_lt (hnum.trans_le (mul_le_mul_of_nonneg_left hlo (by norm_num)))

private theorem adaptGeo (n : ℕ) (hn : 2 ≤ n) :
    6*((1:ℝ)/8)^n ≤ 3/32 ∧ n*(6*((1:ℝ)/8)^n) ≤ 3/16 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, Nat.cast_succ]
    constructor <;> linarith only [ih.1,ih.2]

theorem adaptPosterior_variance {x b : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hb : |b| ≤ 1/5) (s : ℤ) :
    1-(adaptPosterior x b s)^2 ≤ 6*((1-x)/(1+x))^s.natAbs := by
  obtain ⟨c,hc,hm⟩ := adaptPosterior_reflect x b s
  rw [← sq_abs,hm,sq_abs]
  have hc' : |c| ≤ 1/5 := hc.trans_le hb
  refine (adaptPosteriorNat_bounds hx hx' (hc'.trans_lt (by norm_num)) s.natAbs).2.2.trans ?_
  have h₀ : 0 < 1-x := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hlo := (abs_le.mp hc').1
  rw [div_le_iff₀ (by linarith : 0 < 1+c)]
  linarith

theorem adaptFisher_tail {x b : ℝ} (hxl : 79/100 ≤ x) (hxu : x ≤ 81/100)
    (hb : |b| ≤ 18/100) {s : ℤ} (hs : 2 ≤ s.natAbs) :
    adaptFisher x b (7/50) s < 24/25 := by
  have hx : 0 < x := by linarith
  have hx' : x < 1 := by linarith
  have h₀ : 0 < 1-x := by linarith
  have h₁ : (1-x)/(1+x) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := (adaptPosterior_variance hx hx' (hb.trans (by norm_num)) s).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (by norm_num))
  obtain ⟨hl,hu⟩ := adaptGeo _ hs
  have hm := (adaptPosterior_bounds hx hx' (hb.trans_lt (by norm_num)) s).1.le
  refine adaptFisher_bound (by norm_num) hxl hxu (by norm_num) hb (by norm_num)
    (by norm_num) le_rfl hm (h.trans hl) (E := 3/16) ?_ (by norm_num)
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hu

theorem adaptFisher_zero {x b L : ℝ} (hb : |b| < 1) :
    adaptFisher x b L 0 = (x-L*b)^2/(x^2*(1-x^2*b^2)) := by
  have hh : 0 < 1-b^2 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  simp [adaptFisher,mul_div_cancel_right₀ _ hh.ne']

private theorem adaptFisher_fresh {x b : ℝ}
    (hxl : 79999/100000 ≤ x) (hxu : x ≤ 80001/100000)
    (hbl : 16999/100000 ≤ b) (hbu : b ≤ 17001/100000) :
    adaptFisher x b (7/50) 0 < 24/25 := by
  have hb : 0 < b := by linarith
  have hx : 0 < x := by linarith
  rw [adaptFisher_zero (by rw [abs_of_pos hb]; linarith)]
  have he : x^2 * b^2 ≤ (80001/100000)^2 * (17001/100000)^2 := by gcongr
  have hd : (79999/100000)^2 * (1-(80001/100000)^2 * (17001/100000)^2) ≤
      x^2*(1-x^2*b^2) := mul_le_mul (pow_le_pow_left₀ (by norm_num) hxl _)
    (sub_le_sub_left he _) (by norm_num) (sq_nonneg _)
  have ht := pow_le_pow_left₀ (by linarith : 0 ≤ x - 7/50*b)
    (show x-7/50*b ≤ 80001/100000 - 7/50*(16999/100000) by linarith) 2
  rw [div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
  linarith only [ht,hd]

/-- Every balance has a strict Fisher deficit on this explicit open rectangle. -/
theorem adaptFisher_rectangle {x b : ℝ}
    (hx : |x - 4/5| < 1/100000) (hb : |b - 17/100| < 1/100000) (s : ℤ) :
    adaptFisher x b (7/50) s < 24/25 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  obtain ⟨hl',hu'⟩ := abs_lt.mp hb
  have hxl : 79999/100000 ≤ x := by linarith
  have hxu : x ≤ 80001/100000 := by linarith
  have hbl : 16999/100000 ≤ b := by linarith
  have hbu : b ≤ 17001/100000 := by linarith
  have hx₀ : 0 < x := by linarith
  have hb₀ : 0 < b := by linarith
  have hb' : |b| ≤ 17001/100000 := by rwa [abs_of_pos hb₀]
  by_cases hs : 2 ≤ s.natAbs
  · exact adaptFisher_tail (by linarith) (by linarith) (hb'.trans (by norm_num)) hs
  have hu₁ := mul_le_mul hbu hxu hx₀.le (by norm_num)
  have hl₁ := mul_le_mul hbl hxl (by norm_num) hb₀.le
  rcases (show s = -1 ∨ s = 0 ∨ s = 1 by omega) with rfl | rfl | rfl
  · have hm : 729/1000 ≤ |adaptPosterior x b (-1)| ∧ |adaptPosterior x b (-1)| ≤ 73/100 := by
      rw [adaptPosterior_neg_one hx₀, abs_div, abs_neg, abs_of_pos (by linarith : 0 < x-b),
        abs_of_pos (by linarith : 0 < 1-b*x), le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
      constructor <;> linarith
    have hd := sub_le_sub_left (pow_le_pow_left₀ (by norm_num) hm.1 2) 1
    rw [sq_abs] at hd
    refine adaptFisher_bound (by norm_num) hxl hxu (by norm_num) hb' (by norm_num)
      (by norm_num) (by norm_num) hm.2 hd (E := 1-(729/1000)^2) ?_ (by norm_num)
    simpa using hd
  · exact adaptFisher_fresh hxl hxu hbl hbu
  · have hm : 853/1000 ≤ |adaptPosterior x b 1| ∧ |adaptPosterior x b 1| ≤ 855/1000 := by
      rw [adaptPosterior_one hx₀, abs_of_pos (by positivity : 0 < (b+x)/(1+b*x)),
        le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> linarith
    have hd := sub_le_sub_left (pow_le_pow_left₀ (by norm_num) hm.1 2) 1
    rw [sq_abs] at hd
    refine adaptFisher_bound (by norm_num) hxl hxu (by norm_num) hb' (by norm_num)
      (by norm_num) (by norm_num) hm.2 hd (E := 1-(853/1000)^2) ?_ (by norm_num)
    simpa using hd

end ThresholdHC.SharpConstants
end

/-!
# A uniform bound over nonzero balances

After at least one unit of signed imbalance, the absolute posterior
sign mean is at least the drift minus the absolute prior mean. This gives
a strict information margin at b = L = 0. A geometric estimate controls
the extra derivative term uniformly as the direction varies.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

private theorem adaptGeo_aux {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (n : ℕ) :
    n*(1-r)*r^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hr.le
    have hu := mul_le_of_le_one_right (sub_nonneg.mpr hr') (pow_le_one₀ hr.le hr' (n := n+1))
    rw [pow_succ] at hu
    rw [Nat.cast_succ,pow_succ]
    linarith only [h,hu]

private theorem adaptMag_le {x b : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hb : |b| ≤ 1/5) (s : ℤ) :
    x*|(s:ℝ)| *(1-(adaptPosterior x b s)^2) ≤ 6 := by
  let r := (1-x)/(1+x)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hu : r ≤ 1 := (div_le_one (by linarith : 0 < 1+x)).mpr (by linarith)
  have h : x ≤ 1-r := by
    unfold r
    field_simp
    nlinarith
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h₀ := mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (s.natAbs:ℝ)*r^s.natAbs)
  refine (mul_le_mul_of_nonneg_left (adaptPosterior_variance hx hx' hb s)
    (by positivity)).trans ?_
  change x * ↑s.natAbs * (6*r^s.natAbs) ≤ 6
  linarith only [h₀,adaptGeo_aux hr hu s.natAbs]

private theorem adaptPosteriorNat_ge {x b : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hb : |b| ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    x-|b| ≤ adaptPosteriorNat x b n := by
  let r := (1-x)/(1+x)
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hu : r ≤ 1 := (div_le_one (by linarith : 0 < 1+x)).mpr (by linarith)
  have h₁ : 0 < 1+b := by linarith [neg_le_abs b]
  have h₂ : 0 < 1-b := by linarith [le_abs_self b]
  have hrn : r^n ≤ r := by simpa using pow_le_pow_of_le_one hr.le hu hn
  have hc : (1-b)*r^n ≤ (1+|b|)*r :=
    mul_le_mul (by linarith [neg_le_abs b]) hrn (by positivity) (by positivity)
  have hd : (1+x-|b|)*((1+|b|)*r) ≤ (1-x+|b|)*(1-|b|) := by
    unfold r
    field_simp
    linarith only [mul_nonneg (mul_nonneg hx.le (abs_nonneg b)) (sub_nonneg.mpr hb)]
  change x-|b| ≤ ((1+b)-(1-b)*r^n)/((1+b)+(1-b)*r^n)
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1+x-|b|)
  have hf := mul_le_mul_of_nonneg_left (show 1-|b| ≤ 1+b by linarith [neg_le_abs b])
    (show 0 ≤ 1-x+|b| by linarith [abs_nonneg b])
  linarith only [hd,he,hf]

theorem adaptPosterior_ge {x b : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hb : |b| ≤ x) {s : ℤ} (hs : s ≠ 0) :
    x-|b| ≤ |adaptPosterior x b s| := by
  obtain ⟨c,hc,hm⟩ := adaptPosterior_reflect x b s
  rw [hm,← hc]
  exact (adaptPosteriorNat_ge hx hx' (hc.trans_le hb) (by omega : 1 ≤ s.natAbs)).trans
    (le_abs_self _)

/-- Continuous envelope for all nonzero balances near b = L = 0. -/
def adaptEnvelope (x b L : ℝ) :=
  let U := L*(1+6/(1-x^2))
  (1-(x-|b|)^2)/(1-b^2)^2 + (2*(x/(1-b^2))*U+U^2)/(x^2*(1-x^2))

private theorem adaptRatio_bound {x D E T U W A : ℝ}
    (hx : 0 < x) (hD : 0 ≤ D) (hDE : D ≤ E) (hD₁ : D ≤ 1) (hDT : D ≤ T)
    (hu : 0 ≤ U) (hw : 0 < W) (ha : 0 < A) (hae : A ≤ E) :
    (x*D/W + U)^2 / (x^2*E) ≤
      T/W^2 + (2*(x/W)*U+U^2)/(x^2*A) := by
  have he := ha.trans_le hae
  have h₁ : (x*D/W)^2 / (x^2*E) ≤ T/W^2 := by
    have hh := mul_le_mul hDT hDE hD (hD.trans hDT)
    field_simp
    linarith
  have h₂ : (2*(x*D/W)*U+U^2)/(x^2*E) ≤ (2*(x/W)*U+U^2)/(x^2*A) := by
    have hh := div_le_div_of_nonneg_right (mul_le_of_le_one_right hx.le hD₁) hw.le
    apply div_le_div₀ (by positivity) _ (by positivity)
    · exact mul_le_mul_of_nonneg_left hae (sq_nonneg _)
    · gcongr
  rw [show (x*D/W + U)^2 = (x*D/W)^2 + (2*(x*D/W)*U+U^2) by ring, add_div]
  exact add_le_add h₁ h₂

theorem adaptFisher_nonzero {x b L : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hb : |b| ≤ x) (hb' : |b| ≤ 1/5) (hL : 0 ≤ L) {s : ℤ} (hs : s ≠ 0) :
    adaptFisher x b L s ≤ adaptEnvelope x b L := by
  let m := adaptPosterior x b s
  have hm : |m| ≤ 1 := (adaptPosterior_bounds hx hx' (hb.trans_lt hx') s).1.le
  have hm₂ : m^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hm
  have hx₂ : 0 < 1-x^2 := by nlinarith
  have hb₂ : 0 < 1-b^2 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have hD := sub_nonneg.mpr hm₂
  have h₁ : 1-m^2 ≤ 1-x^2*m^2 := sub_le_sub_left
    (mul_le_of_le_one_left (sq_nonneg _) (by linarith)) _
  have h₂ : 1-x^2 ≤ 1-x^2*m^2 := sub_le_sub_left
    (mul_le_of_le_one_right (sq_nonneg _) hm₂) _
  have h₃ : 1-m^2 ≤ 1-(x-|b|)^2 := by
    rw [← sq_abs m]
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hb)
      (adaptPosterior_ge hx hx' hb hs) 2) _
  have htop : |x*(1-m^2)/(1-b^2) - L*(m+x*s*(1-m^2)/(1-x^2))| ≤
      x*(1-m^2)/(1-b^2) + L*(1+6/(1-x^2)) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_of_nonneg (div_nonneg (mul_nonneg hx.le hD) hb₂.le)).le
    rw [abs_mul, abs_of_nonneg hL]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hm ?_)) hL
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hx,abs_of_nonneg hD,abs_of_pos hx₂]
    exact div_le_div_of_nonneg_right (adaptMag_le hx hx' hb' s) hx₂.le
  have hsq := pow_le_pow_left₀ (abs_nonneg _) htop 2
  rw [sq_abs] at hsq
  exact (div_le_div_of_nonneg_right hsq
    (mul_nonneg (sq_nonneg _) (hx₂.le.trans h₂))).trans
      (adaptRatio_bound hx hD h₁ (sub_le_self _ (sq_nonneg _)) h₃
        (by positivity) hb₂ hx₂ h₂)

end ThresholdHC.SharpConstants
end

/-!
# Strict local information loss at every interior drift

First choose a small positive tilt keeping the nonzero balances below
one. The fresh coin then has a strict deficit for all sufficiently small
positive sign means. Both inequalities extend to a common open rectangle.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Filter Set
open scoped Topology

private theorem adaptEnvelope_continuousAt {A : Type*} [TopologicalSpace A] {z : A}
    {x b L : A → ℝ} (hx : ContinuousAt x z) (hb : ContinuousAt b z)
    (hL : ContinuousAt L z) (hx₀ : 0 < x z) (hx₁ : x z < 1) (hb₁ : |b z| < 1) :
    ContinuousAt (fun v => adaptEnvelope (x v) (b v) (L v)) z := by
  have ha : 0 < 1-(x z)^2 := by nlinarith
  have hc : 0 < 1-(b z)^2 := by rw [← sq_abs]; nlinarith [abs_nonneg (b z)]
  unfold adaptEnvelope
  fun_prop (disch := positivity)

private theorem adapt_launch {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ b L : ℝ, 0 < b ∧ b < 1/5 ∧ b < x ∧ 0 < L ∧
      adaptEnvelope x b L < 1 ∧ (x-L*b)^2/(x^2*(1-x^2*b^2)) < 1 := by
  have h₀ : adaptEnvelope x 0 0 < 1 := by
    simp [adaptEnvelope]
    nlinarith
  have h₁ : ContinuousAt (fun L => adaptEnvelope x 0 L) 0 :=
    adaptEnvelope_continuousAt continuousAt_const continuousAt_const continuousAt_id
      hx hx' (by norm_num)
  have he : ∀ᶠ L : ℝ in 𝓝[>] 0, adaptEnvelope x 0 L < 1 :=
    (h₁.eventually (gt_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨L,hL,hL'⟩ := (he.and self_mem_nhdsWithin).exists
  change 0 < L at hL'
  have h₂ : ContinuousAt (fun b => adaptEnvelope x b L) 0 :=
    adaptEnvelope_continuousAt continuousAt_const continuousAt_id continuousAt_const
      hx hx' (by norm_num)
  have he' : ∀ᶠ b : ℝ in 𝓝[>] 0, adaptEnvelope x b L < 1 :=
    (h₂.eventually (gt_mem_nhds hL)).filter_mono nhdsWithin_le_nhds
  have he'' : ∀ᶠ b : ℝ in 𝓝[>] 0, b < min (1/5) (min x (2*x*L/(L^2+x^4))) :=
    (gt_mem_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb₁,hb₀⟩ := (he'.and (he''.and self_mem_nhdsWithin)).exists
  change 0 < b at hb₀
  obtain ⟨hb₂,hb₃⟩ := lt_min_iff.mp hb₁
  obtain ⟨hb₄,hb₅⟩ := lt_min_iff.mp hb₃
  refine ⟨b,L,hb₀,hb₂,hb₄,hL',hb,?_⟩
  have hh : 0 < 1-x^2*b^2 := by
    have hu := mul_le_of_le_one_left (sq_nonneg b) (by nlinarith : x^2 ≤ 1)
    nlinarith
  rw [div_lt_one (by positivity)]
  linarith only [mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).mp hb₅) hb₀]

/-- Every drift has an open rectangle of parameter pairs on which one
fixed direction gives a uniform strict information deficit. -/
theorem adaptFisher_strict {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    ∃ b L κ ε : ℝ, 0 < b ∧ b < 1 ∧ 0 < L ∧ 0 < κ ∧ κ < 1 ∧ 0 < ε ∧
      ∀ y c : ℝ, |y-x| < ε → |c-b| < ε → ∀ s : ℤ, adaptFisher y c L s < κ := by
  obtain ⟨b,L,hb,hb₁,hbx,hL,h₁,h₂⟩ := adapt_launch hx hx'
  obtain ⟨κ,hκ,hκ'⟩ := exists_between (max_lt zero_lt_one (max_lt h₁ h₂))
  obtain ⟨hκ₀,hκ₁⟩ := max_lt_iff.mp hκ
  obtain ⟨hκ₁,hκ₂⟩ := max_lt_iff.mp hκ₁
  have hb' : |b| < 1 := by rw [abs_of_pos hb]; linarith
  have hf : ContinuousAt (fun p : ℝ × ℝ => p.1) (x,b) := continuous_fst.continuousAt
  have hg : ContinuousAt (fun p : ℝ × ℝ => p.2) (x,b) := continuous_snd.continuousAt
  have hE := adaptEnvelope_continuousAt hf hg (continuousAt_const (y := L)) hx hx' hb'
  have hF : ContinuousAt (fun p : ℝ × ℝ =>
      (p.1-L*p.2)^2/(p.1^2*(1-p.1^2*p.2^2))) (x,b) := by
    have hh : 0 < 1-x^2*b^2 := by
      have hu := mul_le_of_le_one_left (sq_nonneg b) (by nlinarith : x^2 ≤ 1)
      nlinarith
    fun_prop (disch := dsimp; positivity)
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (x,b), ∀ s : ℤ, adaptFisher p.1 p.2 L s < κ := by
    filter_upwards [hf.eventually (lt_mem_nhds hx),hf.eventually (gt_mem_nhds hx'),
      hg.abs.eventually_lt hf (by simp [abs_of_pos hb,hbx]),
      hg.abs.eventually (gt_mem_nhds (show |b| < 1/5 by rwa [abs_of_pos hb])),
      hE.eventually (gt_mem_nhds hκ₁),hF.eventually (gt_mem_nhds hκ₂)]
      with p hp hp' hq hq' he hf'
    intro s
    by_cases hs : s = 0
    · subst s
      rw [adaptFisher_zero (hq.trans hp')]
      exact hf'
    exact (adaptFisher_nonzero hp hp' hq.le hq'.le hL.le hs).trans_lt he
  obtain ⟨ε,hε,hte⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨b,L,κ,ε,hb,hbx.trans hx',hL,hκ₀,hκ',hε,fun y c hy hc => ?_⟩
  exact hte (y := (y,c)) (by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]; exact max_lt hy hc)

end ThresholdHC.SharpConstants
end
