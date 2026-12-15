import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import ThresholdHC.SharpConstants.AdaptFisher

/-!
# Directional derivative of the predictive mean

Differentiate the posterior odds for an arbitrary signed balance. All
identities are local to the interior of the parameter space, so the path
need only have the specified tangent at the point of interest.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Filter
open scoped Topology

private theorem adaptOdds_deriv {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t)
    (hu : |f t| < 1) :
    HasDerivAt (fun z => (1+f z)/(1-f z)) ((1+f t)/(1-f t) * (2*a/(1-(f t)^2))) t := by
  obtain ⟨hl,hh⟩ := abs_lt.mp hu
  have ha : 0 < 1 + f t := by linarith
  have hb : 0 < 1 - f t := by linarith
  refine ((hf.const_add 1).fun_div (hf.const_sub 1) hb.ne').congr_deriv ?_
  rw [show 1-(f t)^2 = (1+f t)*(1-f t) by ring]
  field_simp
  ring

private theorem adaptRecover_deriv {m O : ℝ → ℝ} {t u : ℝ}
    (ho : HasDerivAt O (2*O t*u) t) (hp : 0 < O t)
    (he : ∀ᶠ z in 𝓝 t, |m z| < 1 ∧ (1+m z)/(1-m z) = O z) :
    HasDerivAt m ((1-(m t)^2)*u) t := by
  have he' : m =ᶠ[𝓝 t] fun z => (O z - 1)/(O z + 1) := by
    filter_upwards [he] with z hz
    have hh : 0 < 1-m z := sub_pos.mpr (abs_lt.mp hz.1).2
    rw [← hz.2]
    have h₁ : (1+m z)/(1-m z)+1 = 2/(1-m z) := by field_simp; ring
    rw [h₁]
    field_simp
    ring
  refine (((ho.sub_const 1).fun_div (ho.add_const 1)
    (show O t + 1 ≠ 0 by positivity)).congr_deriv ?_).congr_of_eventuallyEq he'
  rw [he'.eq_of_nhds]
  field_simp
  ring

theorem adaptPosterior_deriv {x b : ℝ → ℝ} {L t : ℝ}
    (dx : HasDerivAt x (-L) t) (db : HasDerivAt b 1 t)
    (hx : 0 < x t) (hx' : x t < 1) (hb : |b t| < 1) (s : ℤ) :
    HasDerivAt (fun z => adaptPosterior (x z) (b z) s)
      ((1-(adaptPosterior (x t) (b t) s)^2) * (1/(1-(b t)^2) - s*L/(1-(x t)^2))) t := by
  let r := fun z => (1+b z)/(1-b z)
  let k := fun z => (1+x z)/(1-x z)
  have hk : 0 < k t := div_pos (by linarith) (by linarith)
  have hr : 0 < r t := div_pos (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hb).2])
  have dk := adaptOdds_deriv dx (by rwa [abs_of_pos hx])
  have dr := adaptOdds_deriv db hb
  have dp := (hasDerivAt_zpow s (k t) (Or.inl hk.ne')).comp t dk
  refine adaptRecover_deriv (O := fun z => r z * (k z)^s) ?_ (by positivity) ?_
  · refine (dr.mul dp).congr_deriv ?_
    change r t*(2*1/(1-(b t)^2))*(k t)^s +
      r t*(s*(k t)^(s-1)*(k t*(2*(-L)/(1-(x t)^2)))) = _
    rw [zpow_sub₀ hk.ne',zpow_one]
    field_simp
    ring
  · filter_upwards [dx.continuousAt.eventually (lt_mem_nhds hx),
      dx.continuousAt.eventually (gt_mem_nhds hx'),db.continuousAt.abs.eventually
        (gt_mem_nhds hb)] with z hz hz' hb'
    exact adaptPosterior_bounds hz hz' hb' s

/-- The formula bounded on the adaptation rectangles is precisely the
normalized information of a flip with the posterior predictive mean. -/
theorem adaptFisher_deriv {x b : ℝ → ℝ} {L t : ℝ}
    (dx : HasDerivAt x (-L) t) (db : HasDerivAt b 1 t)
    (hx : 0 < x t) (hx' : x t < 1) (hb : |b t| < 1) (s : ℤ) :
    let ν := fun z => x z * adaptPosterior (x z) (b z) s
    DifferentiableAt ℝ ν t ∧ |ν t| < 1 ∧
      (deriv ν t)^2/(1-(ν t)^2) = (x t)^2 * adaptFisher (x t) (b t) L s := by
  intro ν
  let m := adaptPosterior (x t) (b t) s
  have hd := dx.fun_mul (adaptPosterior_deriv dx db hx hx' hb s)
  refine ⟨hd.differentiableAt,?_,?_⟩
  · unfold ν
    rw [abs_mul,abs_of_pos hx]
    exact (mul_le_of_le_one_right hx.le (adaptPosterior_bounds hx hx' hb s).1.le).trans_lt hx'
  · have hh : deriv ν t = x t*(1-m^2)/(1-(b t)^2) -
        L*(m + x t*s*(1-m^2)/(1-(x t)^2)) := by
      unfold ν m
      rw [hd.deriv]
      ring
    rw [hh]
    unfold ν adaptFisher m
    rw [mul_pow,mul_div_assoc',mul_div_mul_left _ _ (pow_ne_zero _ hx.ne')]

end ThresholdHC.SharpConstants
end

/-!
# Ordered word likelihood for the homogeneous unknown-gap family

Bayes' rule is checked for every feasible pair of flip and head counts.
It identifies the two predictive probabilities, including on a revisited coin.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

/-- Probability of one ordered word of n flips containing k heads. -/
def adaptWord (x b : ℝ) (n k : ℕ) :=
  ((1+b)/2)*((1+x)/2)^k*((1-x)/2)^(n-k) +
  ((1-b)/2)*((1-x)/2)^k*((1+x)/2)^(n-k)

@[simp] theorem adaptWord_zero (x b : ℝ) : adaptWord x b 0 0 = 1 := by
  simp [adaptWord]
  ring

@[fun_prop] theorem continuous_adaptWord {A : Type*} [TopologicalSpace A] {x b : A → ℝ}
    (hx : Continuous x) (hb : Continuous b) (n k : ℕ) :
    Continuous (fun t => adaptWord (x t) (b t) n k) := by
  unfold adaptWord
  fun_prop

@[fun_prop] theorem differentiableAt_adaptWord {x b : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hb : DifferentiableAt ℝ b t) (n k : ℕ) :
    DifferentiableAt ℝ (fun z => adaptWord (x z) (b z) n k) t := by
  unfold adaptWord
  fun_prop

variable {x b : ℝ} (hx : 0 < x) (hx' : x < 1) (hb : |b| < 1)
include hx hx' hb

theorem adaptWord_pos {n k : ℕ} (_hk : k ≤ n) : 0 < adaptWord x b n k := by
  have ha : 0 < 1+b := by linarith [(abs_lt.mp hb).1]
  have hc : 0 < 1-b := by linarith [(abs_lt.mp hb).2]
  have hq : 0 < 1-x := by linarith
  unfold adaptWord
  positivity

theorem adaptWord_posterior {n k : ℕ} (hk : k ≤ n) :
    adaptWord x b n k * adaptPosterior x b (2*k-n) =
      ((1+b)/2)*((1+x)/2)^k*((1-x)/2)^(n-k) -
      ((1-b)/2)*((1-x)/2)^k*((1+x)/2)^(n-k) := by
  let p := (1+x)/2
  let q := (1-x)/2
  let A := (1+b)/2*p^k*q^(n-k)
  let B := (1-b)/2*q^k*p^(n-k)
  have hc : 0 < 1-b := by linarith [(abs_lt.mp hb).2]
  have hq : 0 < q := by unfold q; linarith
  have hp : 0 < p := by unfold p; linarith
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨hm,he⟩ := adaptPosterior_bounds hx hx' hb (2*k-n)
  have hme : 0 < 1-adaptPosterior x b (2*k-n) := sub_pos.mpr (abs_lt.mp hm).2
  have ho : (1+b)/(1-b) * ((1+x)/(1-x))^(2*(k:ℤ)-n) = A/B := by
    have hr : (1+x)/(1-x) = p/q := by
      unfold p q
      rw [div_div_div_cancel_right₀ (by norm_num)]
    rw [hr,show 2*(k:ℤ)-n = (k:ℤ)-↑(n-k) by omega,zpow_sub₀ (by positivity),
      zpow_natCast,zpow_natCast,div_pow p q k,div_pow p q (n-k)]
    unfold A B
    field_simp
  have he' := (div_eq_div_iff hme.ne' hB.ne').mp (he.trans ho)
  change (A+B)*adaptPosterior x b (2*k-n) = A-B
  linarith only [he']

theorem adaptWord_left {n k : ℕ} (hk : k ≤ n) :
    adaptWord x b (n+1) k = adaptWord x b n k * ((1-x*adaptPosterior x b (2*k-n))/2) := by
  have h := adaptWord_posterior hx hx' hb hk
  unfold adaptWord at h ⊢
  rw [show n+1-k=n-k+1 by omega, pow_succ, pow_succ]
  linarith only [congrArg (fun z => x*z) h]

theorem adaptWord_right {n k : ℕ} (hk : k ≤ n) :
    adaptWord x b (n+1) (k+1) = adaptWord x b n k * ((1+x*adaptPosterior x b (2*k-n))/2) := by
  have h := adaptWord_posterior hx hx' hb hk
  unfold adaptWord at h ⊢
  rw [Nat.add_sub_add_right, pow_succ, pow_succ]
  linarith only [congrArg (fun z => x*z) h]

end ThresholdHC.SharpConstants
end
