import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import ThresholdHC.SharpConstants.TreeDual

/-!
# The scalar van Trees inequality and one-coin information

Section 3.1 of the sharp-constants paper. The prior has square root proportional
to `cos (π t / (2 u))`. We integrate the score inequality by exhibiting a
monotone antiderivative. This avoids ever dividing by a vanishing prior at an
endpoint. All risk bounds in this file are bounds on mean **squared** error.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open Real Set Filter
open scoped Topology

/-- Scalar van Trees for a differentiable bias function. The pointwise
hypothesis follows by expanding the second moment of
`a * error - b * score - c`. It allows arbitrary intercepts, biased estimators
and parameter-dependent information bounded by `I`. -/
theorem vanTrees_bias (u δ I R : ℝ) (hu : 0 < u) (hI : 0 ≤ I)
    (f f' : ℝ → ℝ) (hf : ContinuousOn f (Icc (-u) u))
    (hd : ∀ t ∈ Ioo (-u) u, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Ioo (-u) u, ∀ a b c : ℝ,
      2*a*b*(f' t + δ) + 2*a*c*f t ≤ a^2*R + b^2*I + c^2) :
    δ^2 / (I + π^2/u^2) ≤ R := by
  let k := π / (2*u)
  have hk : 0 < k := by unfold k; positivity
  let K := I + π^2/u^2
  have hK : 0 < K := by unfold K; positivity
  have ek : K = I + 4*k^2 := by unfold K k; ring
  let A := K^2*R + δ^2*I - 2*K*δ^2
  let D := 4*δ^2*k^2
  let F := fun t => k*(A+D)*t + (A-D)*(sin (k*t)*cos (k*t))
                    - 4*k*K*δ*(cos (k*t)^2*f t)
  let dF := fun t => 2*k*(A*cos (k*t)^2 + D*sin (k*t)^2 -
    2*K*δ*(cos (k*t)^2*f' t - 2*k*sin (k*t)*cos (k*t)*f t))
  have hF (t : ℝ) (ht : t ∈ Ioo (-u) u) : HasDerivAt F (dF t) t := by
    have dt : HasDerivAt (fun x => k*x) k t := by
      simpa using (hasDerivAt_id' t).const_mul k
    have h₁ := (dt.sin.mul dt.cos).const_mul (A-D)
    have h₂ := ((dt.cos.pow 2).mul (hd t ht)).const_mul (4*k*K*δ)
    convert (((hasDerivAt_id' t).const_mul (k*(A+D))).add h₁).sub h₂ using 1
    dsimp [dF]
    linear_combination k*(A+D) * Real.sin_sq_add_cos_sq (k*t)
  have hpos (t : ℝ) (ht : t ∈ Ioo (-u) u) : 0 ≤ dF t := by
    apply mul_nonneg (by positivity : 0 ≤ 2*k)
    unfold A D
    linarith only [h t ht (K*cos (k*t)) (δ*cos (k*t)) (-2*δ*k*sin (k*t))]
  have hc : ContinuousOn F (Icc (-u) u) := by
    unfold F
    fun_prop
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (f' := dF) (convex_Icc (-u) u) hc
    (by rw [interior_Icc]; exact fun t ht => (hF t ht).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hpos)
  have hle : -u ≤ u := by linarith
  have e := hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have e₁ : k*u = π/2 := by unfold k; field_simp
  simp only [F,mul_neg,e₁,cos_neg,cos_pi_div_two,mul_zero,zero_mul,zero_pow,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,sub_zero] at e
  have hs : 0 ≤ A+D := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos hk hu)
    linarith only [e]
  have hid : A+D = K*(R*K-δ^2) := by unfold A D; rw [ek]; ring
  rw [hid] at hs
  exact (div_le_iff₀ hK).mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right hs hK))

/-- The score inequality entering `vanTrees_bias`, including the centering
term for the prior. No independence of estimator and score is needed. -/
theorem score_quadratic {W : Type*} [Fintype W] (p e s : W → ℝ) (R I : ℝ)
    (hp : ∀ w, 0 ≤ p w) (hm : ∑ w, p w = 1) (hs : ∑ w, p w*s w = 0)
    (hr : ∑ w, p w*(e w)^2 ≤ R) (hi : ∑ w, p w*(s w)^2 ≤ I)
    (a b c : ℝ) :
    2*a*b*(∑ w, p w*s w*e w) + 2*a*c*(∑ w, p w*e w) ≤ a^2*R + b^2*I + c^2 := by
  have lower : (0:ℝ) ≤ ∑ w, p w*(a*e w-b*s w-c)^2 :=
    Finset.sum_nonneg fun w _ => mul_nonneg (hp w) (sq_nonneg _)
  have split (w : W) : p w*(a*e w-b*s w-c)^2 =
      a^2*(p w*(e w)^2) + b^2*(p w*(s w)^2) + c^2*p w -
      2*a*b*(p w*s w*e w) - 2*a*c*(p w*e w) + 2*b*c*(p w*s w) := by ring
  simp only [split,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hm,hs] at lower
  linarith only [lower, mul_le_mul_of_nonneg_left hr (sq_nonneg a),
    mul_le_mul_of_nonneg_left hi (sq_nonneg b)]

/-- Finite-experiment van Trees bound for an affine target. The mass
derivative is given multiplicatively, so null transcripts are allowed. -/
theorem vanTrees_finite {W : Type*} [Fintype W] (p s : ℝ → W → ℝ) (X : W → ℝ)
    (u θ δ I R : ℝ) (hu : 0 < u) (hI : 0 ≤ I)
    (hc : ∀ w, ContinuousOn (fun t => p t w) (Icc (-u) u))
    (hp : ∀ t ∈ Ioo (-u) u, ∀ w, 0 ≤ p t w)
    (hm : ∀ t ∈ Ioo (-u) u, ∑ w, p t w = 1)
    (hd : ∀ t ∈ Ioo (-u) u, ∀ w, HasDerivAt (fun y => p y w) (p t w*s t w) t)
    (hi : ∀ t ∈ Ioo (-u) u, ∑ w, p t w*(s t w)^2 ≤ I)
    (hr : ∀ t ∈ Ioo (-u) u, ∑ w, p t w*(X w-(θ+t*δ))^2 ≤ R) :
    δ^2 / (I + π^2/u^2) ≤ R := by
  let e := fun (t : ℝ) (w : W) => X w-(θ+t*δ)
  let f := fun t => ∑ w, p t w*e t w
  let f' := fun t => (∑ w, p t w*s t w*e t w) - δ
  have center (t : ℝ) (ht : t ∈ Ioo (-u) u) : ∑ w, p t w*s t w = 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hd t ht w)
    have hmass : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 t] (fun y => ∑ w, p y w) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact (hm y hy).symm
    exact (hsum.congr_of_eventuallyEq hmass).unique (hasDerivAt_const t 1)
  apply vanTrees_bias u δ I R hu hI f f'
  · exact continuousOn_finsetSum _ (fun w _ => (hc w).mul (by unfold e; fun_prop))
  · intro t ht
    have de (w : W) : HasDerivAt (fun y => e y w) (-δ) t := by
      simpa [e] using (((hasDerivAt_id' t).mul_const δ).const_add θ).const_sub (X w)
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hd t ht w).mul (de w))
    convert H using 1
    simp only [f',Finset.sum_add_distrib,← Finset.sum_mul,hm t ht]
    ring
  · intro t ht a b c
    simp only [f', sub_add_cancel]
    exact score_quadratic (p t) (e t) (s t) R I (hp t ht) (hm t ht) (center t ht)
      (hr t ht) (hi t ht) a b c

/-- Pointwise lower bound for each likelihood-ratio factor. -/
theorem tilt_factor_le {u H t z : ℝ} (ht : |t| ≤ u) (hz : |z| ≤ H) :
    1-u*H ≤ 1+t*z := by
  have hh : |t*z| ≤ u*H := by
    rw [abs_mul]
    exact mul_le_mul ht hz (abs_nonneg _) ((abs_nonneg _).trans ht)
  linarith only [(abs_le.mp hh).1]

/-- Equation (treeinfo) for a bounded one-coin tree, including zero-work
trees. The hypotheses permit any nonnegative reference weights, without
normalization. In particular one may freeze all the other tapes. -/
theorem oneCoin_information {W : Type*} [Fintype W] (p z T : W → ℝ)
    (u H J t : ℝ) (ht : |t| ≤ u) (huH : u*H < 1) (hJ : 0 ≤ J)
    (hp : ∀ w, 0 ≤ p w) (hz : ∀ w, |z w| ≤ H) (hT : ∀ w, 0 ≤ T w)
    (hprice : ∑ w, p w*(z w)^2 ≤ J*∑ w, p w*T w) :
    (∑ w, p w*(1+t*z w)*((z w)^2/(1+t*z w)^2)) ≤
      J/(1-u*H)^2 * ∑ w, p w*(1+t*z w)*T w := by
  let a := 1-u*H
  have ha : 0 < a := sub_pos.mpr huH
  have hf (w : W) : a ≤ 1+t*z w := tilt_factor_le ht (hz w)
  have h₁ : a*(∑ w, p w*(1+t*z w)*((z w)^2/(1+t*z w)^2)) ≤
      ∑ w, p w*(z w)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := ha.trans_le (hf w)
    calc
      _ ≤ (1+t*z w)*(p w*(1+t*z w)*((z w)^2/(1+t*z w)^2)) :=
        mul_le_mul_of_nonneg_right (hf w)
          (mul_nonneg (mul_nonneg (hp w) h.le) (by positivity))
      _ = p w*(z w)^2 := by field_simp
  have h₂ : a*(∑ w, p w*T w) ≤ ∑ w, p w*(1+t*z w)*T w := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc, mul_comm a]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf w) (hp w)) (hT w)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
  linarith only [mul_le_mul_of_nonneg_left (h₁.trans hprice) ha.le,
    mul_le_mul_of_nonneg_left h₂ hJ]

end ThresholdHC.SharpConstants
end

/-!
# Information in a finite transcript

We work in the likelihood coordinates of §3.1. Labels are indexed by `L` and
the transcript by `W`. No independence of the words *at termination* is
assumed. The sufficient condition for the one-coin price is expressed under
the mixed law in which the selected label is fair and all others are tilted.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Set Filter
open scoped Topology

private theorem product_derivative {L : Type*} [DecidableEq L]
    (s : Finset L) (z : L → ℝ) (t : ℝ) (h : ∀ i, 1+t*z i ≠ 0) :
    HasDerivAt (fun y => ∏ i ∈ s, (1+y*z i))
      ((∏ i ∈ s, (1+t*z i)) * ∑ i ∈ s, z i/(1+t*z i)) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert (((hasDerivAt_id' t).mul_const (z i)).const_add 1).mul ih using 1
    field_simp [h i]

/-- First derivative and diagonal Fisher identity for product likelihoods.
Only normalization near `t` is used in the second derivative calculation. -/
theorem transcript_fisher {W L : Type*} [Fintype W] [Fintype L]
    (p : W → ℝ) (z : W → L → ℝ) (u : ℝ)
    (hpos : ∀ t ∈ Ioo (-u) u, ∀ w i, 0 < 1+t*z w i)
    (hm : ∀ t ∈ Ioo (-u) u, ∑ w, p w*(∏ i, (1+t*z w i)) = 1)
    (t : ℝ) (ht : t ∈ Ioo (-u) u) :
    let P := fun (y : ℝ) w => p w*(∏ i, (1+y*z w i))
    let S := fun (y : ℝ) w => ∑ i, z w i/(1+y*z w i)
    (∀ w, HasDerivAt (fun y => P y w) (P t w*S t w) t) ∧
    (∑ w, P t w*(S t w)^2) = ∑ w, P t w*∑ i, (z w i)^2/(1+t*z w i)^2 := by
  classical
  let P := fun (y : ℝ) w => p w*(∏ i, (1+y*z w i))
  let S := fun (y : ℝ) w => ∑ i, z w i/(1+y*z w i)
  have hP (y : ℝ) (hy : y ∈ Ioo (-u) u) (w : W) :
      HasDerivAt (fun a => P a w) (P y w*S y w) y := by
    have H := product_derivative Finset.univ (z w) y (fun i => (hpos y hy w i).ne')
    simpa only [P,S,mul_assoc] using H.const_mul (p w)
  have hS (w : W) : HasDerivAt (fun y => S y w)
      (∑ i, -(z w i)^2/(1+t*z w i)^2) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have hf := ((hasDerivAt_id' t).mul_const (z w i)).const_add 1
    convert (hasDerivAt_const t (z w i)).div hf (hpos t ht w i).ne' using 1
    ring
  have center (y : ℝ) (hy : y ∈ Ioo (-u) u) : ∑ w, P y w*S y w = 0 := by
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hP y hy w)
    have hmass : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 y] (fun a => ∑ w, P a w) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with a ha
      exact (hm a ha).symm
    exact (hd.congr_of_eventuallyEq hmass).unique (hasDerivAt_const y 1)
  have dd := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hP t ht w).mul (hS w))
  have hz : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t] (fun y => ∑ w, P y w*S y w) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact (center y hy).symm
  have dd0 := (dd.congr_of_eventuallyEq hz).unique (hasDerivAt_const t 0)
  refine ⟨hP t ht, sub_eq_zero.mp ?_⟩
  rw [← Finset.sum_sub_distrib, ← dd0]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [neg_div,Finset.sum_neg_distrib]
  ring

/-- Finite-transcript form of (trees). Here `m` is the direction mean and
`R` bounds squared risk. The reference distribution excludes the tilt.
For each label, `hprice` is the fair one-coin bound averaged over the
environment with all other labels at parameter `t`. -/
theorem transcript_bound {W L : Type*} [Fintype W] [Fintype L]
    (p X : W → ℝ) (z T : W → L → ℝ) (u H J B m R : ℝ)
    (hu : 0 < u) (huH : u*H < 1) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hp : ∀ w, 0 ≤ p w) (hz : ∀ w i, |z w i| ≤ H) (hT : ∀ w i, 0 ≤ T w i) :
    let P := fun (t : ℝ) w => p w*(∏ i, (1+t*z w i))
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w = 1) →
    (∀ t ∈ Ioo (-u) u, ∀ i,
      (∑ w, P t w/(1+t*z w i)*(z w i)^2) ≤ J*∑ w, P t w/(1+t*z w i)*T w i) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(∑ i, T w i) ≤ B) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(X w-(1/2+t*(m/2)))^2 ≤ R) →
    (m^2/4)/(B*J/(1-u*H)^2 + π^2/u^2) ≤ R := by
  intro P hm hprice hw hr
  have hpos (t : ℝ) (ht : t ∈ Ioo (-u) u) (w : W) (i : L) : 0 < 1+t*z w i :=
    (sub_pos.mpr huH).trans_le (tilt_factor_le (abs_lt.mpr ht).le (hz w i))
  have hP (t : ℝ) (ht : t ∈ Ioo (-u) u) (w : W) : 0 ≤ P t w :=
    mul_nonneg (hp w) (Finset.prod_nonneg (fun i _ => (hpos t ht w i).le))
  have hf := transcript_fisher p z u hpos hm
  let S := fun (t : ℝ) w => ∑ i, z w i/(1+t*z w i)
  rw [show m^2/4 = (m/2)^2 by ring]
  refine vanTrees_finite P S X u (1/2) (m/2) (B*J/(1-u*H)^2) R hu (by positivity)
    (fun w => by unfold P; fun_prop) hP hm (fun t ht => (hf t ht).1) ?_ hr
  intro t ht
  have price (i : L) : (∑ w, P t w*((z w i)^2/(1+t*z w i)^2)) ≤
      J/(1-u*H)^2 * ∑ w, P t w*T w i := by
    have h := oneCoin_information (fun w => P t w/(1+t*z w i)) (fun w => z w i)
      (fun w => T w i) u H J t (abs_lt.mpr ht).le huH hJ
      (fun w => div_nonneg (hP t ht w) (hpos t ht w i).le)
      (fun w => hz w i) (fun w => hT w i) (hprice t ht i)
    simpa only [div_mul_cancel₀ _ (hpos t ht _ i).ne'] using h
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => price i)
  rw [Finset.sum_comm,← Finset.mul_sum,Finset.sum_comm (f := fun i w => P t w*T w i)] at agg
  simp only [← Finset.mul_sum] at agg
  rw [(hf t ht).2]
  apply agg.trans
  simpa only [div_mul_eq_mul_div, mul_comm J B] using
    mul_le_mul_of_nonneg_left (hw t ht) (show 0 ≤ J/(1-u*H)^2 by positivity)

/-- The posterior envelope of §4 suffices directly for the transcript bound.
Here `C` can be chosen as `1/α + ε`, and `T w i` is the length of word `i`. -/
theorem posterior_transcript_bound {W L : Type*} [Fintype W] [Fintype L]
    (p X : W → ℝ) (z T : W → L → ℝ) (u H C B m R : ℝ)
    (hu : 0 < u) (huH : u*H < 1) (hB : 0 ≤ B)
    (hp : ∀ w, 0 ≤ p w) (hz : ∀ w i, |z w i| ≤ H) (hT : ∀ w i, 0 ≤ T w i)
    (henv : ∀ w i, |z w i| ≤ C*√(T w i)) :
    let P := fun (t : ℝ) w => p w*(∏ i, (1+t*z w i))
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w = 1) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(∑ i, T w i) ≤ B) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(X w-(1/2+t*(m/2)))^2 ≤ R) →
    (m^2/4)/(B*C^2/(1-u*H)^2 + π^2/u^2) ≤ R := by
  intro P hm hw hr
  refine transcript_bound p X z T u H (C^2) B m R hu huH (sq_nonneg _) hB hp hz hT
    hm ?_ hw hr
  intro t ht i
  have hpos (w : W) (j : L) : 0 < 1+t*z w j :=
    (sub_pos.mpr huH).trans_le (tilt_factor_le (abs_lt.mpr ht).le (hz w j))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hP : 0 ≤ P t w := mul_nonneg (hp w)
    (Finset.prod_nonneg (fun j _ => (hpos w j).le))
  have h := pow_le_pow_left₀ (abs_nonneg _) (henv w i) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (hT w i)] at h
  rw [mul_left_comm (C^2)]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hP (hpos w i).le)

end ThresholdHC.SharpConstants
end

/-!
# Likelihood of one observed word in the sign-tilt submodel

The gap law can be any probability on `Tier6.Gap`, including a law with
atoms at the endpoints of the support. All formulas include null words.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Probability of a *particular* word with `k` heads, for sign kernel `q`. -/
def wordLaw (q : Gap → ℝ) (n k : ℕ) : ℝ :=
  ∫ d, q d*((1/2+(d:ℝ))^k * (1/2-(d:ℝ))^(n-k)) +
    (1-q d)*((1/2-(d:ℝ))^k * (1/2+(d:ℝ))^(n-k)) ∂μ

/-- The fair-sign posterior `E₀[S h(D) | w]`. Division by zero returns zero. -/
def wordPosterior (h : Gap → ℝ) (n k : ℕ) : ℝ :=
  (∫ d, wordSigned n k d * h d ∂μ) / wordProb μ n k

variable {h : Gap → ℝ} {H u t : ℝ}

theorem tilt_sign_valid (hb : ∀ d, |h d| ≤ H) (hu : u*H < 1) (ht : |t| ≤ u)
    (d : Gap) : (1+t*h d)/2 ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ := tilt_factor_le ht (hb d)
  have h₁ := tilt_factor_le (show |-t| ≤ u by simpa) (hb d)
  constructor <;> linarith

theorem tilt_sign_mean (hm : Measurable h) (hb : ∀ d, |h d| ≤ H) (t : ℝ) :
    signMean μ (fun d => (1+t*h d)/2) = 1/2 + t*((∫ d, h d ∂μ)/2) := by
  have hi : Integrable h μ := (integrable_const H).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun d => by rw [Real.norm_eq_abs]; exact hb d))
  unfold signMean
  rw [integral_div,integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  ring

private theorem signed_integrable (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (n k : ℕ) : Integrable (fun d => wordSigned n k d*h d) μ := by
  apply ((integrable_wordMass μ n k).mul_const H).mono'
  · unfold wordSigned
    fun_prop
  · filter_upwards [] with d
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (word_bounds n k d).1 (hb d) (abs_nonneg _) (wordMass_nonneg n k d)

theorem signed_integral_bound (hb : ∀ d, |h d| ≤ H) (n k : ℕ) :
    |∫ d, wordSigned n k d*h d ∂μ| ≤ H*wordProb μ n k := by
  rw [← Real.norm_eq_abs,wordProb,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((integrable_wordMass μ n k).const_mul H)
  filter_upwards [] with d
  rw [Real.norm_eq_abs,abs_mul,mul_comm H]
  exact mul_le_mul (word_bounds n k d).1 (hb d) (abs_nonneg _) (wordMass_nonneg n k d)

theorem wordPosterior_bound (hb : ∀ d, |h d| ≤ H) (n k : ℕ) :
    |wordPosterior μ h n k| ≤ H := by
  have hp := wordProb_nonneg μ n k
  rcases hp.eq_or_lt with he|hl
  · have hH := (abs_nonneg _).trans (hb ⟨1/2, by norm_num⟩)
    simp [wordPosterior, ← he, hH]
  · rw [wordPosterior,abs_div,abs_of_pos hl,div_le_iff₀ hl]
    exact signed_integral_bound μ hb n k

theorem wordPosterior_mul (hb : ∀ d, |h d| ≤ H) (n k : ℕ) :
    wordProb μ n k * wordPosterior μ h n k = ∫ d, wordSigned n k d*h d ∂μ := by
  by_cases he : wordProb μ n k = 0
  · have hh := signed_integral_bound μ hb n k
    rw [he,mul_zero,abs_nonpos_iff] at hh
    rw [he,zero_mul,hh]
  · exact mul_div_cancel₀ _ he

theorem wordReward_posterior (hb : ∀ d, |h d| ≤ H) (n k : ℕ) :
    wordReward μ h n k = wordProb μ n k * (wordPosterior μ h n k)^2 := by
  by_cases he : wordProb μ n k = 0
  · simp [wordReward,he]
  · rw [wordReward,← wordPosterior_mul μ hb]
    field_simp

theorem wordLaw_tilt (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (t : ℝ) (n k : ℕ) :
    wordLaw μ (fun d => (1+t*h d)/2) n k =
      wordProb μ n k * (1+t*wordPosterior μ h n k) := by
  rw [mul_add,mul_one,mul_left_comm _ t,wordPosterior_mul μ hb,wordProb,
    ← integral_const_mul,← integral_add (integrable_wordMass μ n k)
      ((signed_integrable μ hm hb n k).const_mul t)]
  apply integral_congr_ae
  filter_upwards [] with d
  dsimp only [wordMass,wordSigned]
  ring

theorem wordLaw_tilt_children (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (t : ℝ) (n k : ℕ) (hk : k ≤ n) :
    let p := wordLaw μ (fun d => (1+t*h d)/2)
    p (n+1) k + p (n+1) (k+1) = p n k := by
  have he : (∫ d, wordSigned (n+1) k d*h d ∂μ) +
      (∫ d, wordSigned (n+1) (k+1) d*h d ∂μ) = ∫ d, wordSigned n k d*h d ∂μ := by
    rw [← integral_add (signed_integrable μ hm hb _ _) (signed_integrable μ hm hb _ _)]
    apply integral_congr_ae
    filter_upwards [] with d
    rw [(word_children n k hk d).2.2.1,(word_children n k hk d).2.2.2]
    ring
  simp only [wordLaw_tilt μ hm hb,mul_add,mul_one,mul_left_comm (wordProb μ _ _) t,
    wordPosterior_mul μ hb]
  linarith only [wordProb_children μ n k hk,congrArg (fun x => t*x) he]

theorem wordLaw_tilt_root (hm : Measurable h) (hb : ∀ d, |h d| ≤ H) (t : ℝ) :
    wordLaw μ (fun d => (1+t*h d)/2) 0 0 = 1 := by
  rw [wordLaw_tilt μ hm hb]
  simp [wordPosterior,wordSigned,wordProb_root]

end ThresholdHC.SharpConstants
end

/-!
# Finite adaptive sampling with revisits

The policy is a finite binary tree, with a choice of label at every internal
flip node. Another node type splits the seed mass. Distinct leaves may have
identical counts and different estimates. The remaining flip allowances `b`
are per label and serve only to index finite-horizon Bellman potentials.

The central inequality `SamplingTree.label_bound` prices every read of a
distinguished coin while allowing the policy to interleave arbitrary other
coins. Instead of freezing tapes, we propagate a one-coin supermartingale
through the adaptive tree. This also covers a coin that is never started.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset

variable {W L : Type*} [DecidableEq W] [DecidableEq L]

/-- A finite tree with leaves in `W`, labels in `L`, terminal seed weights
`q`, read counts `N` and head counts `K`. The start state consists of the
remaining allowances, seed mass, current counts, and the set of leaves. -/
inductive SamplingTree (q : W → ℝ) (N K : W → L → ℕ) :
    (L → ℕ) → ℝ → (L → ℕ) → (L → ℕ) → Finset W → Prop
  | stop (b : L → ℕ) (w : W) : SamplingTree q N K b (q w) (N w) (K w) {w}
  | flip {b n k : L → ℕ} {c : ℝ} {left right : Finset W} (i : L)
      (disj : Disjoint left right)
      (tail : SamplingTree q N K b c (update n i (n i+1)) k left)
      (head : SamplingTree q N K b c (update n i (n i+1)) (update k i (k i+1)) right) :
      SamplingTree q N K (update b i (b i+1)) c n k (left ∪ right)
  | randomize {b n k : L → ℕ} {c₀ c₁ : ℝ} {left right : Finset W}
      (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (disj : Disjoint left right)
      (a : SamplingTree q N K b c₀ n k left)
      (b' : SamplingTree q N K b c₁ n k right) :
      SamplingTree q N K b (c₀+c₁) n k (left ∪ right)

variable {q : W → ℝ} {N K : W → L → ℕ} {b n k : L → ℕ} {c : ℝ} {s : Finset W}

theorem SamplingTree.seed_nonneg (tree : SamplingTree q N K b c n k s) (hc : 0 ≤ c) :
    ∀ w ∈ s, 0 ≤ q w := by
  induction tree with
  | stop => simpa
  | flip _ _ _ _ ih₀ ih₁ =>
    intro w hw
    exact (mem_union.mp hw).elim (ih₀ hc w) (ih₁ hc w)
  | randomize h₀ h₁ _ _ _ ih₀ ih₁ =>
    intro w hw
    exact (mem_union.mp hw).elim (ih₀ h₀ w) (ih₁ h₁ w)

/-- Backward induction for an unnormalized supermartingale. -/
theorem SamplingTree.expectation_le (tree : SamplingTree q N K b c n k s)
    (hc : 0 ≤ c) (hk : k ≤ n)
    (g : (L → ℕ) → (L → ℕ) → ℝ)
    (V : (L → ℕ) → (L → ℕ) → (L → ℕ) → ℝ)
    (hstop : ∀ b n k, k ≤ n → g n k ≤ V b n k)
    (hflip : ∀ b n k : L → ℕ, k ≤ n → ∀ i,
      V b (update n i (n i+1)) k +
        V b (update n i (n i+1)) (update k i (k i+1)) ≤
      V (update b i (b i+1)) n k) :
    ∑ w ∈ s, q w * g (N w) (K w) ≤ c * V b n k := by
  induction tree with
  | stop b w =>
    rw [sum_singleton]
    exact mul_le_mul_of_nonneg_left (hstop b _ _ hk) hc
  | @flip b n k c left right i disj _ _ ih₀ ih₁ =>
    have h₀ : k ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using Nat.le.step (hk i)
      · simpa [hj] using hk j
    have h₁ : update k i (k i+1) ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hk i
      · simpa [hj] using hk j
    rw [sum_union disj]
    apply (add_le_add (ih₀ hc h₀) (ih₁ hc h₁)).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hflip b n k hk i) hc
  | randomize h₀ h₁ disj _ _ ih₀ ih₁ =>
    rw [sum_union disj, add_mul]
    exact add_le_add (ih₀ h₀ hk) (ih₁ h₁ hk)

private theorem separate_label (p : ℕ → ℕ → ℝ) (a : Finset L) (i : L)
    (hi : i ∈ a) (n k : L → ℕ) (y : ℕ) :
    (∏ j ∈ a, p (update n i (n i+1) j) (update k i y j)) =
      p (n i+1) y * ∏ j ∈ a.erase i, p (n j) (k j) := by
  rw [← mul_prod_erase a _ hi, update_self, update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [(mem_erase.mp hj).1]

private theorem split_label (p : ℕ → ℕ → ℝ) (a : Finset L) (i : L)
    (hi : i ∈ a) (n k : L → ℕ) (hk : k ≤ n)
    (hp : ∀ n k, k ≤ n → p (n+1) k + p (n+1) (k+1) = p n k) :
    (∏ j ∈ a, p (update n i (n i+1) j) (k j)) +
      (∏ j ∈ a, p (update n i (n i+1) j) (update k i (k i+1) j)) =
    ∏ j ∈ a, p (n j) (k j) := by
  have h₀ := separate_label p a i hi n k (k i)
  rw [update_eq_self] at h₀
  rw [h₀,separate_label p a i hi n k (k i+1), ← add_mul, hp _ _ (hk i),mul_prod_erase a (fun j => p (n j) (k j)) hi]

variable [Fintype L]

/-- A consistent one-coin word law yields a normalized adaptive transcript. -/
theorem SamplingTree.normalized (tree : SamplingTree q N K b 1 0 0 s)
    (p : ℕ → ℕ → ℝ) (hr : p 0 0 = 1)
    (hp : ∀ n k, k ≤ n → p (n+1) k + p (n+1) (k+1) = p n k) :
    (∑ w ∈ s, q w*∏ j, p (N w j) (K w j)) = 1 := by
  have both (x : ℝ) : x * (∑ w ∈ s, q w*∏ j, p (N w j) (K w j)) ≤ x := by
    let V := fun (_ n k : L → ℕ) => x*∏ j, p (n j) (k j)
    have h := tree.expectation_le zero_le_one le_rfl (V 0) V
      (fun _ _ _ _ => le_rfl) (fun _ n k hk i => by
        dsimp only [V]
        rw [← mul_add,split_label p univ i (mem_univ i) n k hk hp])
    simp only [V, Pi.zero_apply,hr,prod_const_one,mul_one,one_mul] at h
    rw [mul_sum]
    simpa only [mul_left_comm x] using h
  linarith only [both 1,both (-1)]

/-- A one-coin superharmonic majorant controls expected payoff for that
label under an adaptive interleaving. The other coins have law `p`. -/
theorem SamplingTree.label_bound (tree : SamplingTree q N K b 1 0 0 s)
    (i : L) (p g : ℕ → ℕ → ℝ) (V : ℕ → ℕ → ℕ → ℝ)
    (hn : ∀ n k, 0 ≤ p n k)
    (hp : ∀ n k, k ≤ n → p (n+1) k + p (n+1) (k+1) = p n k)
    (hr : V (b i) 0 0 ≤ 0)
    (hstop : ∀ d n k, k ≤ n → g n k ≤ V d n k)
    (hflip : ∀ d n k, k ≤ n → V d (n+1) k + V d (n+1) (k+1) ≤ V (d+1) n k) :
    (∑ w ∈ s, q w*((∏ j ∈ univ.erase i, p (N w j) (K w j))*g (N w i) (K w i))) ≤ 0 := by
  let P := fun (n k : L → ℕ) => ∏ j ∈ univ.erase i, p (n j) (k j)
  have hP (n k : L → ℕ) : 0 ≤ P n k := prod_nonneg (fun _ _ => hn _ _)
  let F := fun (b n k : L → ℕ) => P n k*V (b i) (n i) (k i)
  apply (tree.expectation_le zero_le_one le_rfl (fun n k => P n k*g (n i) (k i)) F
    (fun d n k hk => mul_le_mul_of_nonneg_left (hstop _ _ _ (hk i)) (hP n k)) ?_).trans
  · rw [one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hP 0 0) hr
  intro d n k hk j
  by_cases hj : j = i
  · subst j
    have e₀ : P (update n i (n i+1)) k = P n k := by
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1]
    have e₁ : P (update n i (n i+1)) (update k i (k i+1)) = P n k := by
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1]
    simp only [F,e₀,e₁,update_self,← mul_add]
    exact mul_le_mul_of_nonneg_left (hflip _ _ _ (hk i)) (hP n k)
  · have hs := split_label p (univ.erase i) j (mem_erase.mpr ⟨hj,mem_univ _⟩) n k hk hp
    simp only [F,P,update_of_ne (Ne.symm hj),← add_mul,hs,le_refl]

end ThresholdHC.SharpConstants
end

/-!
# The transcript bound for adaptive trees

We combine the normalized gap-mixture word law, the Bellman price of a
single unknown coin, and the cosine-prior inequality. The hypotheses on an
estimator are just its sampling tree and bounds on expected work and risk.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset
open ThresholdHC.Tier6 (Gap signMean)
open ThresholdHC.StoppingProgram

variable (μ : Measure Gap) [IsProbabilityMeasure μ] {h : Gap → ℝ} {H : ℝ}

/-- The root can also stop without starting a coin. -/
theorem oneCoinJ_bellman (hb : ∀ d, |h d| ≤ H) (d : ℕ) :
    bellman (wordReward μ h) (wordProb μ) (oneCoinJ μ h) d 0 0 ≤ 0 := by
  have hz : wordReward μ h 0 0 = 0 := by simp [wordReward,wordSigned]
  cases d with
  | zero => rw [bellman,hz]
  | succ d =>
    rw [bellman,hz,wordProb_root,mul_one]
    obtain ⟨a,ha⟩ := (rootBellman_maximum (wordReward μ h) (wordProb μ) (oneCoinJ μ h) d).2
    exact max_le le_rfl (ha.ge.trans (sub_nonpos.mpr
      ((div_le_iff₀ (rootWork_pos μ d a)).mp (oneCoinJ_ge μ hb d a))))

variable {W L : Type*} [DecidableEq W] [DecidableEq L] [Fintype W] [Fintype L]
    {q : W → ℝ} {N K : W → L → ℕ} {b : L → ℕ}

/-- Replacing one label's tilt by the fair sign law makes its information
at most `oneCoinJ` times its expected number of reads. -/
theorem SamplingTree.mixed_price (tree : SamplingTree q N K b 1 0 0 univ)
    (hb : ∀ d, |h d| ≤ H) (i : L) (t : ℝ) (p : ℕ → ℕ → ℝ)
    (hpos : ∀ n k, 0 < 1+t*wordPosterior μ h n k)
    (htilt : ∀ n k, p n k = wordProb μ n k*(1+t*wordPosterior μ h n k))
    (hadd : ∀ n k, k ≤ n → p (n+1) k + p (n+1) (k+1) = p n k) :
    let z := fun w => wordPosterior μ h (N w i) (K w i)
    let Q := fun w => (q w*∏ j, p (N w j) (K w j))/(1+t*z w)
    (∑ w, Q w*(z w)^2) ≤ oneCoinJ μ h * ∑ w, Q w*(N w i:ℝ) := by
  intro z Q
  let J := oneCoinJ μ h
  let r := wordReward μ h
  let m := wordProb μ
  let V := fun d n k => bellman r m J d n k - J*(n:ℝ)*m n k
  let g := fun n k => r n k - J*(n:ℝ)*m n k
  have hn (n k : ℕ) : 0 ≤ p n k := by
    rw [htilt]
    exact mul_nonneg (wordProb_nonneg μ n k) (hpos n k).le
  have hr : V (b i) 0 0 ≤ 0 := by simpa [V,r,m,J] using oneCoinJ_bellman μ hb (b i)
  have hstop (d n k : ℕ) (_ : k ≤ n) : g n k ≤ V d n k := by
    apply sub_le_sub_right
    cases d with
    | zero => exact le_rfl
    | succ d => exact le_max_left _ _
  have hflip (d n k : ℕ) (hk : k ≤ n) :
      V d (n+1) k + V d (n+1) (k+1) ≤ V (d+1) n k := by
    have hc : m (n+1) k + m (n+1) (k+1) = m n k := wordProb_children μ n k hk
    have he : bellman r m J d (n+1) k + bellman r m J d (n+1) (k+1) - J*m n k ≤
        bellman r m J (d+1) n k := le_max_right _ _
    unfold V
    push_cast
    linarith only [he,congrArg (fun x => J*((n:ℝ)+1)*x) hc]
  have hprice := tree.label_bound i p g V hn hadd hr hstop hflip
  have he (w : W) : Q w =
      q w*(∏ j ∈ univ.erase i, p (N w j) (K w j))*m (N w i) (K w i) := by
    unfold Q z m
    rw [← mul_prod_erase univ _ (mem_univ i), htilt (N w i) (K w i)]
    field_simp [(hpos (N w i) (K w i)).ne']
  apply sub_nonpos.mp
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_of_eq_of_le _ hprice
  refine sum_congr rfl fun w _ => ?_
  dsimp only [g,r,J,z,m]
  rw [he,wordReward_posterior μ hb]
  unfold m
  ring

/-- Equation (trees) for all finite adaptive policies, with arbitrary
probability law on gaps, bounded measurable direction, finite seed branches
and arbitrary real outputs. The experiment is defined by the word
probabilities under the actual sign kernel `f`. -/
theorem SamplingTree.risk_bound (tree : SamplingTree q N K b 1 0 0 univ)
    (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (X : W → ℝ) (B u R : ℝ) (hB : 0 ≤ B) (hu : 0 < u) (huH : u*H < 1) :
    let P := fun (f : Gap → ℝ) w => q w*∏ j, wordLaw μ f (N w j) (K w j)
    (∀ f, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      ∑ w, P f w*(∑ i, (N w i:ℝ)) ≤ B) →
    (∀ f, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      ∑ w, P f w*(X w-signMean μ f)^2 ≤ R) →
    ((∫ d, h d ∂μ)^2/4)/(B*oneCoinJ μ h/(1-u*H)^2 + π^2/u^2) ≤ R := by
  intro P hw hr
  let z := fun w i => wordPosterior μ h (N w i) (K w i)
  let T := fun w i => (N w i:ℝ)
  let p := fun w => q w*∏ i, wordProb μ (N w i) (K w i)
  let f := fun (t : ℝ) (d : Gap) => (1+t*h d)/2
  have hf (t : ℝ) : Measurable (f t) := by unfold f; fun_prop
  have hvalid (t : ℝ) (ht : t ∈ Ioo (-u) u) : ∀ d, f t d ∈ Icc (0:ℝ) 1 :=
    tilt_sign_valid hb huH (abs_lt.mpr ht).le
  have hp (w : W) : 0 ≤ p w := mul_nonneg (tree.seed_nonneg zero_le_one w (mem_univ w))
    (prod_nonneg fun _ _ => wordProb_nonneg μ _ _)
  have he (t : ℝ) (w : W) :
      p w*(∏ i, (1+t*z w i)) = P (f t) w := by
    simp only [p,P,f,z,wordLaw_tilt μ hm hb,prod_mul_distrib,mul_assoc]
  have hJ : 0 ≤ oneCoinJ μ h :=
    (show 0 ≤ 4*(∫ d : Gap, (d:ℝ)*h d ∂μ)^2 by positivity).trans (oneCoinJ_one_flip μ hb)
  refine transcript_bound p X z T u H (oneCoinJ μ h) B (∫ d, h d ∂μ) R
    hu huH hJ hB hp (fun _ _ => wordPosterior_bound μ hb _ _) (fun _ _ => Nat.cast_nonneg _)
    ?_ ?_ ?_ ?_
  · intro t _
    simp_rw [he]
    exact tree.normalized (wordLaw μ (f t)) (wordLaw_tilt_root μ hm hb t)
      (wordLaw_tilt_children μ hm hb t)
  · intro t ht i
    simp_rw [he]
    exact tree.mixed_price μ hb i t (wordLaw μ (f t))
      (fun n k => (sub_pos.mpr huH).trans_le
        (tilt_factor_le (abs_lt.mpr ht).le (wordPosterior_bound μ hb n k)))
      (wordLaw_tilt μ hm hb t) (wordLaw_tilt_children μ hm hb t)
  · intro t ht
    simp_rw [he]
    exact hw _ (hf t) (hvalid t ht)
  · intro t ht
    simp_rw [he,← tilt_sign_mean μ hm hb t]
    exact hr _ (hf t) (hvalid t ht)

end ThresholdHC.SharpConstants
end

/-!
# Passing the finite transcript bound to limits

The risk class below is the closure of the finite adaptive experiments in
squared risk, with the budget fixed. The approximation condition is explicit.
The asymptotic result allows a vanishing information denominator, and takes
the supremum over *all* bounded measurable directions in the extended reals.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)

/-- Arbitrarily accurate finite adaptive realizations at the prescribed
expected budget. `R` is a bound on squared error. -/
def ApproximableRisk (μ : Measure Gap) (B R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (m l : ℕ) (q X : Fin m → ℝ) (N K : Fin m → Fin l → ℕ) (b : Fin l → ℕ),
    SamplingTree q N K b 1 0 0 univ ∧
    ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      let P := fun w => q w*∏ j, wordLaw μ f (N w j) (K w j)
      (∑ w, P w*(∑ i, (N w i:ℝ))) ≤ B ∧
      (∑ w, P w*(X w-signMean μ f)^2) ≤ R + ε

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

/-- Passing to the limit in the finite risk bound at fixed budget. -/
theorem ApproximableRisk.lower_bound {B R u H : ℝ} {h : Gap → ℝ}
    (hR : ApproximableRisk μ B R) (hB : 0 ≤ B)
    (hm : Measurable h) (hb : ∀ d, |h d| ≤ H) (hu : 0 < u) (huH : u*H < 1) :
    ((∫ d, h d ∂μ)^2/4)/(B*oneCoinJ μ h/(1-u*H)^2 + π^2/u^2) ≤ R := by
  by_contra! hbad
  obtain ⟨x,hx,hx'⟩ := exists_between hbad
  obtain ⟨m,l,q,X,N,K,b,tree,hr⟩ := hR (x-R) (sub_pos.mpr hx)
  have he := tree.risk_bound μ hm hb X B u (R+(x-R)) hB hu huH
    (fun f hf hv => (hr f hf hv).1) (fun f hf hv => (hr f hf hv).2)
  linarith only [he,hx']

/-- The order of limits in the transcript lower bound. Keeping the last
division in the extended reals also handles a zero direction. -/
private theorem directional_liminf (R : ℝ → ℝ) (m H J : ℝ) (hJ : 0 ≤ J)
    (hr : ∀ u : ℝ, 0 < u → u*H < 1 → ∀ᶠ B : ℝ in atTop,
      (m^2/4)/(B*J/(1-u*H)^2 + π^2/u^2) ≤ (R B)^2) :
    ENNReal.ofReal (m^2)/(4*ENNReal.ofReal J) ≤
      liminf (fun B => ENNReal.ofReal (B*(R B)^2)) atTop := by
  let D := fun u : ℝ => 4*(J/(1-u*H)^2)
  have hd : Tendsto D (𝓝[>] 0) (𝓝 (4*J)) := by
    have hc : ContinuousAt D 0 := by
      unfold D
      fun_prop (disch := norm_num)
    simpa [D] using hc.continuousWithinAt (s := Ioi (0 : ℝ))
      |>.tendsto
  have hd' := ENNReal.Tendsto.const_div (a := ENNReal.ofReal (m^2))
    (ENNReal.tendsto_ofReal hd) (Or.inr ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)] at hd'
  norm_num only [ENNReal.ofReal_ofNat] at hd'
  apply le_of_tendsto hd'
  have huH : ∀ᶠ u in 𝓝[>] (0:ℝ), u*H < 1 := by
    have hu : Tendsto (fun u : ℝ => u*H) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((continuous_id.mul continuous_const).tendsto (0:ℝ)) :
          Tendsto (fun x : ℝ => x*H) (𝓝[>] 0) (𝓝 (0*H)))
    exact hu.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,huH] with u hu ht
  change 0 < u at hu
  let d := fun B : ℝ => 4*(J/(1-u*H)^2 + (π^2/u^2)/B)
  have hlim : Tendsto d atTop (𝓝 (D u)) := by
    simpa [d,D] using (((tendsto_id.const_div_atTop (π^2/u^2)).const_add
      (J/(1-u*H)^2)).const_mul 4)
  have hlim' := ENNReal.Tendsto.const_div (a := ENNReal.ofReal (m^2))
    (ENNReal.tendsto_ofReal hlim) (Or.inr ENNReal.ofReal_ne_top)
  rw [← hlim'.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hr u hu ht] with B hB h
  have hden : 0 < d B := by unfold d; positivity
  rw [← ENNReal.ofReal_div_of_pos hden]
  apply ENNReal.ofReal_le_ofReal
  have hid : m^2 / d B = B * ((m^2/4)/(B*J/(1-u*H)^2 + π^2/u^2)) := by
    have e : d B = 4*(B*J/(1-u*H)^2 + π^2/u^2)/B := by
      unfold d
      have hh := sub_pos.mpr ht
      field_simp
    rw [e,div_div_eq_mul_div,← div_div]
    ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left h hB.le

/-- The asymptotic lower bound in §3.1 for any sequence of risks admitting
finite approximations. No inverse-moment assumption is required. -/
theorem oneCoinDual_le_liminf (R : ℝ → ℝ)
    (hr : ∀ᶠ B : ℝ in atTop, ApproximableRisk μ B ((R B)^2)) :
    oneCoinDual μ ≤ liminf (fun B => ENNReal.ofReal (B*(R B)^2)) atTop := by
  unfold oneCoinDual
  refine iSup_le fun h => ?_
  obtain ⟨hm,H,hb⟩ := h.property
  have hJ : 0 ≤ oneCoinJ μ h.val :=
    (show 0 ≤ 4*(∫ d : Gap, (d:ℝ)*h.val d ∂μ)^2 by positivity).trans
      (oneCoinJ_one_flip μ hb)
  refine directional_liminf R _ H _ hJ ?_
  intro u hu huH
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with B hR hB
  exact hR.lower_bound μ hB hm hb hu huH

end ThresholdHC.SharpConstants
end
