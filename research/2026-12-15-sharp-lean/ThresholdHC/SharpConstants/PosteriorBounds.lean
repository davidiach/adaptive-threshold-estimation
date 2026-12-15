import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination
import ThresholdHC.SharpConstants.HeatWalk
import ThresholdHC.SharpConstants.Modulus
import ThresholdHC.SharpConstants.TreeDual

/-!
Derivatives of relative likelihoods allow a comparison with uniform
gaps without a Gaussian approximation. The variable x is drift, 2D.
-/
noncomputable section
namespace ThresholdHC.SharpConstants

def postL (n k : ℕ) (x : ℝ) : ℝ := (1+x)^k*(1-x)^(n-k)
def postW (n k : ℕ) (x : ℝ) : ℝ := (postL n k x + postL n k (-x))/2
def postR (n k : ℕ) (x : ℝ) : ℝ := (1+x)^(k+1)*(1-x)^(n-k)
def postD (n k : ℕ) (x : ℝ) : ℝ :=
  ((k:ℝ)+1)*postW n k x - ((n:ℝ)-k)*postW n (k+1) x

theorem postD_differentiable (n k : ℕ) : Differentiable ℝ (postD n k) := by
  unfold postD postW postL
  fun_prop

end ThresholdHC.SharpConstants
end

/-!
For moderate head-count imbalance, the symmetric likelihood derivative
has a fixed sign beyond drift 10/√n. The power inequality includes x = 1.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real

private theorem post_power_ratio (s : ℕ) {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    (1+2*(s:ℝ)*x)*(1-x)^s ≤ (1+x)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ,pow_succ,pow_succ]
    have hb := pow_nonneg (sub_nonneg.mpr h1) s
    have hz : 0 ≤ (2+4*(s:ℝ))*x^2*(1-x)^s := by positivity
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+x))
    linarith only [hz]

private theorem post_signed_powers (s : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)
    (hy : (s:ℝ) ≤ y) (hs : 1 + (s:ℝ)*x ≤ y*x) :
    ((s:ℝ)-y)*(1+x)^s + ((s:ℝ)+y)*(1-x)^s ≤ 0 := by
  have hb := pow_nonneg (sub_nonneg.mpr h1) s
  have hi := mul_le_mul_of_nonpos_left (post_power_ratio s hx h1) (sub_nonpos.mpr hy)
  have hc := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 2*(s:ℝ)*(1-x)^s by positivity)
  linarith only [hi,hc]

theorem postD_tail {n k : ℕ} (hk : k < n) (hl : n-k ≤ k)
    (hm : 2*(k:ℝ)-n ≤ 4*√n) {x : ℝ} (hx : 10 / √n ≤ x) (h1 : x ≤ 1) :
    postD n k x ≤ 0 := by
  let m := n-(k+1)
  let s := k-m
  have hmk : m+s = k := by omega
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs₀ : (s:ℝ) + n = 2*(k:ℝ)+1 := by
    exact_mod_cast (show s+n = 2*k+1 by omega)
  have hs : (s:ℝ) ≤ 4*√n+1 := by linarith only [hs₀,hm]
  have hr := Real.sqrt_pos.mpr hn
  have hx₀ : 0 ≤ x := le_trans (by positivity) hx
  have ht := (div_le_iff₀ hr).mp hx
  have hr' : 10 ≤ √n :=
    ht.trans (mul_le_of_le_one_left hr.le h1)
  have ht' := mul_le_mul_of_nonneg_right ht hr.le
  rw [mul_assoc,Real.mul_self_sqrt hn.le] at ht'
  have hy : (s:ℝ) ≤ ((n:ℝ)+1)*x := by
    linarith only [ht',hs,hr',hx₀]
  have hv : 1 + (s:ℝ)*x ≤ ((n:ℝ)+1)*x*x := by
    have hv₀ := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ x*√n by positivity)
    rw [mul_mul_mul_comm x _ x _,Real.mul_self_sqrt hn.le] at hv₀
    linarith only [hv₀,ht,h1,mul_le_mul_of_nonneg_right hs hx₀,sq_nonneg x]
  have hp := post_signed_powers s hx₀ h1 hy hv
  have hb := pow_nonneg (sub_nonneg.mpr h1) m
  have ha := pow_nonneg (show 0 ≤ 1+x by positivity) m
  have he : n-k = m+1 := by omega
  have he' : (s:ℝ) = 2*(k:ℝ)+1-n := by linarith only [hs₀]
  apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1+x)^m*(1-x)^m/2 by positivity) hp)
  apply le_of_eq
  have hp₁ (z : ℝ) : z^k = z^m*z^s := by rw [← pow_add,hmk]
  simp only [postD,postW,postL,he,← sub_eq_add_neg,sub_neg_eq_add,pow_succ,hp₁,he']
  unfold m
  ring

end ThresholdHC.SharpConstants
end

/-!
Relative word likelihoods under a gap law. In a central interval the
integrand is uniformly bounded below. This gives a denominator estimate
which does not assume the law has a density.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)

theorem postW_mass (n k : ℕ) (hk : k ≤ n) (d : Gap) :
    postW n k (2*d.val) = 2^n * wordMass n k d := by
  unfold postW postL wordMass
  rw [show 1 + 2*d.val = 2 * (1/2 + d.val) by ring,
      show 1 - 2*d.val = 2 * (1/2 - d.val) by ring,
      show 1 + -(2*d.val) = 2 * (1/2 - d.val) by ring,
      show 1 - -(2*d.val) = 2 * (1/2 + d.val) by ring]
  simp only [mul_pow]
  conv_rhs => lhs; rw [← Nat.add_sub_of_le hk, pow_add]
  ring

theorem postW_central {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hl : n-k ≤ k)
    {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 1 / √n) :
    1/4 ≤ postW n k x := by
  have hp : 0 < (n:ℝ) := by positivity
  have hs : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n from hn))
  have hx1 : x ≤ 1 := hb.trans (one_div_le_one_div_of_le one_pos hs |>.trans_eq (by norm_num))
  have ht : (n:ℝ)*x^2 ≤ 1 := by
    have hh := pow_le_pow_left₀ (mul_nonneg hx (Real.sqrt_nonneg _))
      ((le_div_iff₀ (by positivity : 0 < √n)).mp hb) 2
    rwa [mul_pow,Real.sq_sqrt hp.le,one_pow,mul_comm] at hh
  have hhalf : ((n-k:ℕ):ℝ)*x^2 ≤ 1/2 := by
    have h : 2 * ((n-k:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n-k) ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ -(x^2) by nlinarith) (n-k)
  rw [← sub_eq_add_neg] at he
  have hc : 1/2 ≤ (1-x^2)^(n-k) := by linarith
  have hb' : (1-x^2)^(n-k) ≤ postL n k x := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring, mul_pow, postL]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+x) hl)
      (pow_nonneg (by linarith) _)
  have he' : 0 ≤ postL n k (-x) := by
    unfold postL
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  unfold postW
  linarith

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem postW_central_lower {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (hl : n-k ≤ k) :
    gapCDF μ (1/(2*√n)) / 4 ≤ 2^n * wordProb μ n k := by
  let S := {d : Gap | d.val ≤ 1/(2*√n)}
  have hm : MeasurableSet S := measurableSet_le measurable_subtype_coe measurable_const
  have hh : (∫ d, S.indicator (fun _ => (1:ℝ)/4) d ∂μ) ≤
      ∫ d, 2^n * wordMass n k d ∂μ := by
    refine integral_mono ((integrable_const _).indicator hm)
      ((integrable_wordMass μ n k).const_mul _) fun d => ?_
    by_cases h : d ∈ S
    · rw [indicator_of_mem h, ← postW_mass n k hk]
      apply postW_central hn hk hl (by have := d.property.1; positivity)
      change d.val ≤ 1/(2*√n) at h
      rw [le_div_iff₀ (by positivity : 0 < √n)]
      rw [le_div_iff₀ (by positivity : 0 < 2*√n)] at h
      linarith
    · rw [indicator_of_notMem h]
      exact mul_nonneg (by positivity) (wordMass_nonneg _ _ _)
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul, integral_const_mul] at hh
  simpa only [gapCDF, S, wordProb, mul_one_div] using hh

theorem postD_integral_law {n k : ℕ} (hk : k < n) :
    (∫ d : Gap, postD n k (2*d.val) ∂μ) =
      2^n * (((k:ℝ)+1)*wordProb μ n k - ((n:ℝ)-k)*wordProb μ n (k+1)) ∧
    Integrable (fun d : Gap => postD n k (2*d.val)) μ := by
  simp only [postD, postW_mass n k hk.le, postW_mass n (k+1) hk]
  have hi (j : ℕ) (c : ℝ) := ((integrable_wordMass μ n j).const_mul ((2:ℝ)^n)).const_mul c
  constructor
  · rw [integral_sub (hi k _) (hi (k+1) _)]
    simp only [integral_const_mul, wordProb]
    ring
  · exact (hi k _).sub (hi _ _)

end ThresholdHC.SharpConstants
end

/-!
# A primitive for the posterior recurrence

The signed likelihood difference has a primitive given by the odd
part of a one-step likelihood. In the central range of balances its
boundary contribution is uniformly small far enough into the tail.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Filter

theorem postR_hasDerivAt {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    HasDerivAt (postR n k)
      (((k:ℝ)+1)*postL n k x - ((n:ℝ)-k)*postL n (k+1) x) x := by
  have hd := (((hasDerivAt_id' x).const_add (1:ℝ)).pow (k+1)).mul
    (((hasDerivAt_id' x).const_sub (1:ℝ)).pow (n-k))
  convert hd using 1
  · rfl
  simp only [postL,Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk,
    show n-(k+1) = n-k-1 by omega]
  ring

theorem postD_primitive {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    HasDerivAt (fun y => (postR n k y - postR n k (-y))/2) (postD n k x) x := by
  have hd := (postR_hasDerivAt hk (-x)).comp x (hasDerivAt_id' x).neg
  convert ((postR_hasDerivAt hk x).sub hd).div_const 2 using 1
  · rfl
  unfold postD postW
  ring

theorem postD_integral {n k : ℕ} (hk : k ≤ n) (a : ℝ) :
    (∫ x in (0:ℝ)..a, postD n k x) = (postR n k a - postR n k (-a))/2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => postD_primitive hk x)
    ((postD_differentiable n k).continuous.intervalIntegrable _ _)]
  simp

/-- Uniform one-sided estimate, valid even when the balance is negative. -/
theorem postD_integral_bound {n k : ℕ} (hk : k ≤ n)
    (hb : 2*(k:ℝ)-n ≤ 4*√n) {M : ℝ} (hM : 36 ≤ M) (hn : M ≤ √n) :
    (∫ x in (0:ℝ)..M/√n, postD n k x) ≤ exp (-M) := by
  have hm : 0 < M := by linarith
  have hs : 0 < √n := hm.trans_le hn
  let a := M / √n
  have ha : |a| ≤ 1 := by
    rw [abs_of_pos (div_pos hm hs)]
    exact (div_le_one hs).mpr hn
  have h₀ : 0 ≤ postR n k (-a) :=
    heatLike_nonneg (by rwa [abs_neg]) _ _
  have h₁ : postR n k a ≤ exp (-M) := by
    refine (heatLike_bound ha (k+1) (n-k)).trans (exp_le_exp.mpr ?_)
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]
    have h₁ : ((k:ℝ)+1-((n:ℝ)-k))*a ≤ 5*M := by
      calc
        _ ≤ 5*√n*a := mul_le_mul_of_nonneg_right (by linarith) (div_pos hm hs).le
        _ = 5*M := by unfold a; field_simp
    have h₂ : (n:ℝ)*a^2 = M^2 := by
      rw [show (n:ℝ) = (√n)^2 from (Real.sq_sqrt (Nat.cast_nonneg n)).symm]
      unfold a
      field_simp
    have h₃ : ((k:ℝ)+1+((n:ℝ)-k))*a^2 ≥ M^2 := by
      rw [← h₂]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hM hm.le]
  rw [postD_integral hk]
  change (postR n k a - postR n k (-a))/2 ≤ _
  linarith only [h₀,h₁,exp_pos (-M)]

theorem postD_integral_small (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 10 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < n → n-k ≤ k →
      2*(k:ℝ)-n ≤ 4*√n → (∫ x in (0:ℝ)..M/√n, postD n k x) ≤ ε := by
  let M := max 36 (1/ε)
  have hM : 36 ≤ M := le_max_left _ _
  have hεM : 1/ε ≤ M := le_max_right _ _
  have he : exp (-M) ≤ ε := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _),mul_comm]
    exact (div_le_iff₀ hε).mp (hεM.trans (by linarith [Real.add_one_le_exp M]))
  refine ⟨M, by linarith, ?_⟩
  have ht : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop M)] with n hn
  intro k hk _ hb
  exact (postD_integral_bound hk.le hb hM hn).trans he

end ThresholdHC.SharpConstants
end

/-!
# Compact bounds for the posterior difference kernel

Factor the signed derivative as a product of the likelihood with two
fewer powers than the primitive and an affine function. Both factors
are controlled on the central scale, also at negative arguments.
-/

noncomputable section

open Real Set Filter

namespace ThresholdHC.SharpConstants

private theorem post_pow_deriv (u : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (u:ℝ) * z^(u-1) = z^u * u / z := by
  cases u with
  | zero => simp
  | succ u =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

theorem post_heatLike_deriv (u v : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun z => heatLike z u v)
      (heatLike x u v * (((u:ℝ)-v) - (u+v:ℝ)*x) / (1-x^2)) x := by
  have hp := abs_lt.mp hx
  have h1 : 0 < 1+x := by linarith
  have h2 : 0 < 1-x := by linarith
  have h3 : 0 < 1-x^2 := by nlinarith
  convert (((hasDerivAt_id' x).const_add 1).pow u).mul (((hasDerivAt_id' x).const_sub 1).pow v)
    using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold heatLike
  rw [post_pow_deriv u h1.ne', post_pow_deriv v h2.ne']
  field_simp
  ring

private theorem post_affine_bound {M n a b x : ℝ}
    (hn : 1 ≤ n) (ha : |a| ≤ 5 * √n) (hb : |b| ≤ 2*n)
    (hx : |x| ≤ M / √n) : |a - b*x| ≤ (5+2*M)*√n := by
  have hn0 : 0 < n := by linarith
  have hr := Real.sqrt_pos.mpr hn0
  apply (abs_sub _ _).trans
  rw [abs_mul]
  refine (add_le_add ha (mul_le_mul hb hx (abs_nonneg _) (by positivity))).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hn0.le]
  ring

private theorem post_factor_bound {M : ℝ} (hm : 1 ≤ M) {n u v : ℕ}
    (hn : 1 ≤ (n:ℝ)) (huv : u+v+1=n) (ha : |(u:ℝ)-v| ≤ 5*√n)
    {x : ℝ} (hx : |x| ≤ M/√n) (hx' : |x| ≤ 1/2) :
    let F (z : ℝ) := heatLike z u v * (((u:ℝ)-v) - (n+1:ℝ)*z)
    |F x| ≤ (exp (5*M)*(5+2*M))*√n ∧
    |deriv F x| ≤ (2*exp (5*M)*(5+2*M)^2 + 2*exp (5*M))*n := by
  intro F
  have hn0 : 0 < (n:ℝ) := by linarith
  have hm0 : 0 < M := by linarith
  have hr := sqrt_pos.mpr hn0
  have huv' : (u:ℝ)+v+1=n := by exact_mod_cast huv
  have haa := post_affine_bound hn ha
    (show |(n:ℝ)+1| ≤ 2*n by rw [abs_of_pos (by positivity)]; linarith) hx
  have hab := post_affine_bound hn ha
    (show |(u:ℝ)+v| ≤ 2*n by rw [abs_of_nonneg (by positivity)]; linarith) hx
  have hx1 : |x| < 1 := by linarith
  have hden : 1/2 ≤ 1-x^2 := by rw [abs_le] at hx'; nlinarith
  have hden' : 0 < 1-x^2 := by linarith
  have he : |heatLike x u v| ≤ exp (5*M) := by
    rw [abs_of_nonneg (heatLike_nonneg hx1.le _ _)]
    refine (heatLike_bound hx1.le _ _).trans (exp_le_exp.mpr ?_)
    apply (sub_le_self _ (by positivity)).trans
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul ha hx (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have he' : |heatLike x u v * (((u:ℝ)-v) - (u+v:ℝ)*x) / (1-x^2)| ≤
      2 * exp (5*M) * (5+2*M)*√n := by
    rw [abs_div, abs_of_pos hden', abs_mul, div_le_iff₀ hden']
    refine (mul_le_mul he hab (abs_nonneg _) (exp_pos _).le).trans ?_
    have h := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ 2*exp (5*M)*(5+2*M)*√n by positivity)
    linarith only [h]
  constructor
  · unfold F
    rw [abs_mul, mul_assoc]
    exact mul_le_mul he haa (abs_nonneg _) (exp_pos _).le
  · have hd := (post_heatLike_deriv u v hx1).mul
      (((hasDerivAt_id' x).const_mul (n+1:ℝ)).const_sub ((u:ℝ)-v))
    have hed : deriv F x = _ := hd.deriv
    rw [hed]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul (heatLike _ _ _), abs_neg, mul_one, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    refine (add_le_add (mul_le_mul he' haa (abs_nonneg _) (by positivity))
      (mul_le_mul he (by linarith : (n:ℝ)+1 ≤ 2*n) (by positivity) (exp_pos _).le)).trans_eq ?_
    linear_combination 2 * exp (5*M) * (5+2*M)^2 * Real.sq_sqrt hn0.le

theorem postD_smooth {M : ℝ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k < n → n-k ≤ k →
      2*(k:ℝ)-n ≤ 4*√n → ∀ x ∈ Icc 0 (M/√n),
      |postD n k x| ≤ C*√n ∧ |deriv (postD n k) x| ≤ C*n := by
  let B := exp (5*M)*(5+2*M)
  let D := 2*exp (5*M)*(5+2*M)^2 + 2*exp (5*M)
  have hm0 : 0 < M := by linarith
  refine ⟨max B D, by unfold B D; positivity, ?_⟩
  have hs : Tendsto (fun n : ℕ => √n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (2*M), eventually_ge_atTop (1:ℕ)] with n hr hn
  intro k hk hk' hbal x hx
  let v := n-k-1
  have hv : k+v+1=n := by unfold v; omega
  have hv' : (k:ℝ)+v+1=n := by exact_mod_cast hv
  have hnn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr0 : 0 < √n := Real.sqrt_pos.mpr (by linarith)
  have ha : |(k:ℝ)-v| ≤ 5*√n := by
    have hkv : (v:ℝ) ≤ k := by exact_mod_cast (show v ≤ k by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hkv)]
    linarith
  have hx1 : |x| ≤ M/√n := by rw [abs_of_nonneg hx.1]; exact hx.2
  have hx2 := hx1.trans ((div_le_iff₀ hr0).mpr (by linarith : M ≤ 1/2 * √n))
  let F (z : ℝ) := heatLike z k v * (((k:ℝ)-v)-(n+1:ℝ)*z)
  have hd : Differentiable ℝ F := by unfold F heatLike; fun_prop
  have he : postD n k = fun z => (F z + F (-z))/2 := by
    funext z
    unfold postD postW postL F heatLike
    rw [show n-k=v+1 by omega, show n-(k+1)=v by omega]
    simp only [pow_succ]
    rw [← hv']
    ring
  have hder : deriv (postD n k) x = (deriv F x - deriv F (-x))/2 := by
    have h := ((hd x).hasDerivAt.add ((hd (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)).div_const 2
    rw [he]
    simpa [sub_eq_add_neg] using! h.deriv
  obtain ⟨hx3,hx4⟩ := post_factor_bound hM hnn hv ha hx1 hx2
  obtain ⟨hx5,hx6⟩ := post_factor_bound hM hnn hv ha (x := -x) (by rwa [abs_neg]) (by rwa [abs_neg])
  change |F x| ≤ B*√n at hx3
  change |F (-x)| ≤ B*√n at hx5
  change |deriv F x| ≤ D*n at hx4
  change |deriv F (-x)| ≤ D*n at hx6
  rw [hder, he]
  constructor
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (b := B*√n) ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le)
    linarith only [abs_add_le (F x) (F (-x)), hx3,hx5]
  · rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine le_trans (b := D*n) ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    linarith only [abs_sub (deriv F x) (deriv F (-x)),hx4,hx6]

end ThresholdHC.SharpConstants
end
