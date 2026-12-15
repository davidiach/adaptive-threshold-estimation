import ThresholdHC.Revisits.CapRates

/-!
# Terminal and initial values of the capped Bayes bound

At a leaf the product bound gives a uniform lower bound for the
curvature of the weighted quadratic risk. Completing the square then
yields the same affine expression in the two second moments and the
mixed moment that is propagated through the tree.
-/

namespace ThresholdHC.Revisits.Envelope

noncomputable def cert (r : ℝ) (t : ℕ) (P Q V W : ℝ) : ℝ :=
  (P+Q)/8 - ((1+8*r^2/125^2)^t*(V+W) - 2*(1-r^2/125^2)^t*P*Q)/(16*0.957)

/-- Every scalar estimator dominates the certificate at terminal time. -/
theorem cert_leaf (r z : ℝ) {P Q V W : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hc : 0.957^2 ≤ P*Q) (hv : P^2 ≤ V) (hw : Q^2 ≤ W) :
    cert r 0 P Q V W ≤ (P*(z-1)^2 + Q*z^2)/2 := by
  have hs : 2*0.957 ≤ P+Q := by
    nlinarith only [hp, hq, hc, sq_nonneg (P-Q)]
  simp only [cert, pow_zero, one_mul, mul_one]
  rw [sub_le_comm, le_div_iff₀ (by norm_num)]
  linarith only [hv, hw, mul_le_mul_of_nonneg_right hs (sq_nonneg (z-1/2)),
    sq_nonneg (4*0.957*(z-1/2) - (P-Q))]

/-- At the root the correction for perturbing zero drift to `η`
preserves the target risk bound. -/
theorem cert_root {m : ℕ} {r : ℝ} (hm : 39 ≤ m) (hr : 0 < r)
    (he : (m:ℝ)*r^2 = (2.9:ℝ)^2) {η : ℝ} (hη : η = 1/(1000000*m)) :
    (0.50060 * (124/125 + 2/(2.9*125)))^2 < (1-η)^m * cert r m 1 1 1 1 := by
  have hm' : (39:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hb : r^2 ≤ 2.9^2/39 := by
    linarith only [he, mul_le_mul_of_nonneg_right hm' (sq_nonneg r)]
  have he' : (m:ℝ)*η = 1/1000000 := by rw [hη]; field_simp
  have hη' : η ≤ 1 := by
    rw [hη]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hkeep : 0.999999 ≤ (1-η)^m := by
    rw [sub_eq_add_neg]
    linarith only [he', one_add_mul_le_pow (show (-2:ℝ) ≤ -η by linarith) m]
  have hcert : 0.249365 ≤ cert r m 1 1 1 1 := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -(r^2/125^2) by linarith) m
    unfold cert
    rw [sub_eq_add_neg (1:ℝ) (r^2/125^2)]
    rw [le_sub_comm, div_le_iff₀ (by norm_num)]
    linarith only [h, he, (rates hm hr he).1]
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul hkeep hcert (by norm_num) (by linarith only [hkeep]))

end ThresholdHC.Revisits.Envelope
