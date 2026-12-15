import ThresholdHC.SharpConstants.Adaptation
import ThresholdHC.SharpConstants.Information

/-!
# An integrated local score bound for adaptation

The score inequality is integrated against the cosine-squared prior.
Its weight vanishes at the two endpoints. Applying the fundamental
theorem of calculus to a weighted bias needs only a pointwise upper
bound on its derivative, with no division by the prior at the boundary.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter Metric
open scoped Topology

theorem adapt_cos_integral {z u k : ℝ} (hu : 0 < u) (hk : 0 < k) (he : k*u = π/2) :
    (∫ t in Icc (z-u) (z+u), cos (k*(t-z))^2) = u := by
  let F := fun t => (t-z)/2 + sin (k*(t-z))*cos (k*(t-z))/(2*k)
  have hd (t) : HasDerivAt F (cos (k*(t-z))^2) t := by
    have dt : HasDerivAt (fun y => k*(y-z)) k t := by
      simpa using ((hasDerivAt_id' t).sub_const z).const_mul k
    convert! (((hasDerivAt_id' t).sub_const z).div_const 2).add
      ((dt.sin.mul dt.cos).div_const (2*k)) using 1
    field_simp
    linear_combination Real.sin_sq_add_cos_sq (k*(t-z))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((show Continuous (fun t => cos (k*(t-z))^2) by fun_prop).intervalIntegrable _ _)]
  simp only [F, show z-u-z = -u by ring, add_sub_cancel_left, mul_neg, he, cos_neg,
    cos_pi_div_two, mul_zero, zero_div, add_zero]
  ring

theorem adapt_vanTrees_integral {z u I : ℝ} (hu : 0 < u) (hi : 0 ≤ I)
    {f f' Y : ℝ → ℝ} (hf : ContinuousOn f (Icc (z-u) (z+u)))
    (hd : ∀ t ∈ Ioo (z-u) (z+u), HasDerivAt f (f' t) t)
    (hy : IntegrableOn Y (Icc (z-u) (z+u)))
    (h : ∀ t ∈ Ioo (z-u) (z+u), ∀ a b c : ℝ,
      2*a*b*(f' t + 1/2) + 2*a*c*f t ≤ a^2*Y t + b^2*I + c^2) :
    1 / (4 * (I + π^2/u^2)) ≤
      ∫ t in Icc (z-u) (z+u), Y t * (cos (π/(2*u)*(t-z))^2/u) := by
  let k := π/(2*u)
  let K := I + π^2/u^2
  have hk : 0 < k := by unfold k; positivity
  have he : k*u = π/2 := by unfold k; field_simp
  have hK : 0 < K := by unfold K; positivity
  have ek : K = I + 4*k^2 := by unfold K k; ring
  let C := fun t => cos (k*(t-z))^2
  let F := fun t => K*(C t*f t) + k*(sin (k*(t-z))*cos (k*(t-z)))
  let D := fun t => K*(C t*f' t - 2*k*sin (k*(t-z))*cos (k*(t-z))*f t) +
    k^2*(C t - sin (k*(t-z))^2)
  have hF (t : ℝ) (ht : t ∈ Ioo (z-u) (z+u)) : HasDerivAt F (D t) t := by
    have dt : HasDerivAt (fun y => k*(y-z)) k t := by
      simpa using ((hasDerivAt_id' t).sub_const z).const_mul k
    convert! ((((dt.cos.pow 2).mul (hd t ht)).const_mul K).add
      ((dt.sin.mul dt.cos).const_mul k)) using 1
    unfold D C
    simp only [Pi.pow_apply]
    ring
  have hc : ContinuousOn F (Icc (z-u) (z+u)) := by unfold F C; fun_prop
  have hC : Continuous C := by unfold C; fun_prop
  have hY := hy.mul_continuousOn hC.continuousOn isCompact_Icc
  have hCi := hC.integrableOn_Icc (a := z-u) (b := z+u) (μ := volume)
  have hbound : IntegrableOn (fun t => K^2*(Y t*C t) - (K/4)*C t) (Icc (z-u) (z+u)) :=
    (hY.const_mul _).sub (hCi.const_mul _)
  have hle : z-u ≤ z+u := by linarith
  have hb := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hle hc
    (fun t ht => (hF t ht).hasDerivWithinAt) hbound (fun t ht => by
      have hh := h t ht (K*cos (k*(t-z))) ((1/2)*cos (k*(t-z))) (-(k*sin (k*(t-z))))
      unfold D C
      linear_combination hh + (cos (k*(t-z))^2 / 4) * ek)
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
    integral_sub (hY.const_mul _) (hCi.const_mul _), integral_const_mul, integral_const_mul,
    show (∫ t in Icc (z-u) (z+u), C t) = u from adapt_cos_integral hu hk he] at hb
  simp only [F, C, show z-u-z = -u by ring, add_sub_cancel_left, mul_neg, he, cos_neg,
    cos_pi_div_two, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, zero_mul, add_zero,
    sub_zero] at hb
  change 1/(4*K) ≤ ∫ t in Icc (z-u) (z+u), Y t * (C t/u)
  simp_rw [← mul_div_assoc]
  rw [integral_div]
  field_simp
  apply le_of_mul_le_mul_left _ hK
  unfold C
  linarith only [hb]

/-- Finite transcript version for the sign-mean target. Vanishing word
probabilities are allowed because the derivative identity is multiplicative. -/
theorem adapt_vanTrees_finite {W : Type*} [Fintype W] (p s : ℝ → W → ℝ)
    (X : W → ℝ) (z u I : ℝ) (hu : 0 < u) (hi : 0 ≤ I)
    (hc : ∀ w, ContinuousOn (fun t => p t w) (Icc (z-u) (z+u)))
    (hp : ∀ t ∈ Ioo (z-u) (z+u), ∀ w, 0 ≤ p t w)
    (hm : ∀ t ∈ Ioo (z-u) (z+u), ∑ w, p t w = 1)
    (hd : ∀ t ∈ Ioo (z-u) (z+u), ∀ w, HasDerivAt (fun y => p y w) (p t w*s t w) t)
    (hI : ∀ t ∈ Ioo (z-u) (z+u), ∑ w, p t w*(s t w)^2 ≤ I) :
    1 / (4 * (I + π^2/u^2)) ≤ ∫ t in Icc (z-u) (z+u),
      (∑ w, p t w * (X w - (1+t)/2)^2) * (cos (π/(2*u)*(t-z))^2/u) := by
  let e := fun (t : ℝ) (w : W) => X w-(1+t)/2
  let f := fun t => ∑ w, p t w*e t w
  let f' := fun t => (∑ w, p t w*s t w*e t w) - 1/2
  have center (t : ℝ) (ht : t ∈ Ioo (z-u) (z+u)) : ∑ w, p t w*s t w = 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => hd t ht w)
    have hmass : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 t] (fun y => ∑ w, p y w) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact (hm y hy).symm
    exact (hsum.congr_of_eventuallyEq hmass).unique (hasDerivAt_const t 1)
  apply adapt_vanTrees_integral (f := f) (f' := f') hu hi
  · exact continuousOn_finsetSum _ (fun w _ => (hc w).mul (by unfold e; fun_prop))
  · intro t ht
    have de (w : W) : HasDerivAt (fun y => e y w) (-(1/2)) t :=
      (((hasDerivAt_id' t).const_add 1).div_const 2).const_sub (X w)
    have H := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hd t ht w).mul (de w))
    convert H using 1
    simp only [f',Finset.sum_add_distrib,← Finset.sum_mul,hm t ht]
    ring
  · exact (continuousOn_finsetSum _ (fun w _ =>
      (hc w).mul (by fun_prop))).integrableOn_compact isCompact_Icc
  · intro t ht a b c
    simp only [f', sub_add_cancel]
    exact score_quadratic (p t) (e t) (s t) _ I (hp t ht) (hm t ht) (center t ht)
      le_rfl (hI t ht) a b c

end ThresholdHC.SharpConstants
end

/-!
# From a local clipped risk bound to the density theorem

For an interior center z choose radius M / √n. Normalize the cosine
prior on this interval, multiply the loss by n, and cancel the matching
factor in both terms of the van Trees denominator.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter Metric
open scoped Topology

theorem adapt_bayes_of_local {R : ℕ → ℝ → ℝ} {U : Set ℝ} {a L κ : ℝ} (ho : IsOpen U)
    (h : ∀ (n : ℕ), 0 < n → ∀ z u : ℝ, 0 < u → Icc (z-u) (z+u) ⊆ U →
      ∃ Y : ℝ → ℝ, IntegrableOn Y (Icc (z-u) (z+u)) ∧
        (∀ t ∈ Icc (z-u) (z+u), Y t ≤ R n t ∧ Y t ≤ u^2) ∧
        1 / (4 * (n * κ * (a-L*z + |L| * u)^2 + π^2/u^2)) ≤
          ∫ t in Icc (z-u) (z+u), Y t * (cos (π/(2*u)*(t-z))^2/u)) :
    AdaptBayesLine R U a L κ := by
  intro z hz M hM
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  have ht : Tendsto (fun n : ℕ => M/√n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (gt_mem_nhds hr)] with n hn hnr
  let u := M/√n
  have hu : 0 < u := by unfold u; positivity
  have hseg : Icc (z-u) (z+u) ⊆ U := by
    rw [← Real.closedBall_eq_Icc]
    exact (closedBall_subset_closedBall (le_of_lt hnr)).trans hsub
  obtain ⟨Y, hy, hb, hl⟩ := h n hn z u hu hseg
  let k := π/(2*u)
  let w := fun t => cos (k*(t-z))^2/u
  have hk : 0 < k := by unfold k; positivity
  have he : k*u = π/2 := by unfold k; field_simp
  have hw : Continuous w := by unfold w; fun_prop
  have hu2 : u^2 = M^2/n := by
    unfold u
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  dsimp only
  rw [Real.closedBall_eq_Icc]
  refine ⟨w, fun t => n * Y t, hw.integrableOn_Icc, ?_, ?_, ?_, ?_, ?_⟩
  · change (∫ t in Icc (z-u) (z+u), cos (k*(t-z))^2/u) = 1
    rw [integral_div,adapt_cos_integral hu hk he,div_self hu.ne']
  · intro t _
    unfold w
    exact ⟨by positivity,div_le_div_of_nonneg_right (by
      linarith only [sin_sq_add_cos_sq (k*(t-z)),sq_nonneg (sin (k*(t-z)))]) hu.le⟩
  · intro t ht
    have hh := hb t ht
    refine ⟨mul_le_mul_of_nonneg_left hh.1 (Nat.cast_nonneg _), ?_⟩
    exact (mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg n)).trans_eq (by
      rw [hu2,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)])
  · exact IntegrableOn.mul_continuousOn (hy.const_mul (n:ℝ)) hw.continuousOn isCompact_Icc
  · change 1 / (4 * (κ * (a-L*z + |L| * u)^2 + π^2/M^2)) ≤
      ∫ t in Icc (z-u) (z+u), n * Y t * w t
    have hid : 4 * (n * κ * (a-L*z + |L| * u)^2 + π^2/u^2) =
        n * (4 * (κ * (a-L*z + |L| * u)^2 + π^2/M^2)) := by
      rw [hu2]
      field_simp
    rw [hid] at hl
    simp_rw [mul_assoc (n:ℝ) (Y _) (w _)]
    rw [integral_const_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n))
    rw [← mul_div_assoc (n:ℝ) (1:ℝ), mul_div_mul_left _ _ (by positivity : (n:ℝ) ≠ 0)]

end ThresholdHC.SharpConstants
end
