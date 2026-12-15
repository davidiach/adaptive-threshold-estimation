import ThresholdHC.SharpConstants.SparseTrial

/-! # Charging the one-step potential inequality over a randomized experiment -/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory

private theorem average_prior {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (t : ℝ) (c : Ω → ℝ → ℝ → ℝ)
    (hc : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, Integrable (fun ω => c ω a b) μ) :
    Integrable (fun ω => prior t (c ω)) μ ∧
    (∫ ω, prior t (c ω) ∂μ) = prior t (fun a b => ∫ ω, c ω a b ∂μ) := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hn : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have ha : Integrable (fun ω => c ω 1 1 + c ω (-1) (-1)) μ := (hc 1 hp 1 hp).add (hc (-1) hn (-1) hn)
  have hb : Integrable (fun ω => c ω (-1) 1 + c ω 1 (-1)) μ := (hc (-1) hn 1 hp).add (hc 1 hp (-1) hn)
  refine ⟨((ha.const_mul (1+t)).add (hb.const_mul (1-t))).div_const 4,?_⟩
  unfold prior
  rw [integral_div,integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_add (hc _ hp _ hp) (hc _ hn _ hn),
    integral_add (hc _ hn _ hp) (hc _ hp _ hn)]

private theorem prior_max {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ → ℝ} {M : ℝ}
    (h : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, f a b ≤ M) :
    prior t f ≤ M := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hn : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  unfold prior
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (h 1 hp 1 hp) (h (-1) hn (-1) hn))
    (show 0 ≤ 1+t by linarith [ht.1]), mul_le_mul_of_nonneg_left
    (add_le_add (h (-1) hn 1 hp) (h 1 hp (-1) hn)) (sub_nonneg.mpr ht.2)]

theorem expected_bound_of_step {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {J : ℕ} (hJ : 0 < J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hstop : ∀ (T : Tape) (z : ℝ), lowerRisk e J t T ≤
      prior t (fun a b => likelihood e a b T * (z-target e a b)^2))
    (hflip : ∀ (T : Tape) (i : ℕ), lowerRisk e J t T ≤
      (lowerRisk e J t (read T i true) + lowerRisk e J t (read T i false))/2 +
      stepRate e J t * prior t (fun a b => likelihood e a b T))
    {B : ℝ} (hB : 0 ≤ B) :
    expectedGain B e ≤ 1 - ((1-e)^2*(1-t^2) + ((1-e)*t+e)^2) + stepRate e J t * B := by
  let L := stepRate e J t
  have hL : 0 ≤ L := by
    have := odds_pos he
    have hp : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
    unfold L stepRate
    positivity
  have htrial (T : Tape) (c f : ℝ → ℝ → ℝ) (h : Trial e T c f) :
      lowerRisk e J t T ≤ prior t f + L * prior t c := by
    induction h with
    | stop T z => simpa [prior] using hstop T z
    | @flip i T c d f g _ _ ha hb =>
      refine (hflip T i).trans ?_
      unfold prior at ha hb ⊢
      change _ + L * _ ≤ _
      linarith only [ha,hb]
    | mix p hp _ _ ha hb =>
      unfold prior at ha hb ⊢
      linarith only [mul_le_mul_of_nonneg_left ha hp.1,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.2)]
    | @random T Ω ms ν hν c f _ hc hf ih =>
      obtain ⟨hci,hce⟩ := average_prior ν t c hc
      obtain ⟨hfi,hfe⟩ := average_prior ν t f hf
      have hh := integral_mono (integrable_const _) (hfi.add (hci.const_mul L)) ih
      simp only [Pi.add_apply] at hh
      rw [integral_const,probReal_univ,one_smul,integral_add hfi (hci.const_mul L),
        integral_const_mul,hfe,hce] at hh
      exact hh
  have hroot : lowerRisk e J t [] = (1-e)^2*(1-t^2) + ((1-e)*t+e)^2 := by
    norm_num [lowerRisk,weight,potentialAt,safeValue,capital,survivor,inventory,discount,baseline]
  have h₀ : (0:ℝ) ∈ expectedImprovements B e := by
    refine ⟨_,_,Trial.stop [] 0,?_⟩
    intro a ha b hb
    have hv : |target e a b| ≤ 1 := by
      rw [abs_le]
      unfold target
      constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2,he.1,he.2]
    refine ⟨hB,sub_nonneg.mpr ?_⟩
    simp only [likelihood,List.map_nil,List.prod_nil,one_mul,zero_sub,neg_sq]
    exact (sq_le_sq.mpr (hv.trans (le_abs_self _))).trans (by norm_num)
  apply csSup_le ⟨_,h₀⟩
  rintro g ⟨c,f,h,hg⟩
  have hc := prior_max ht (f := c) (M := B) (fun a ha b hb => (hg a ha b hb).1)
  have hf := prior_max ht (f := f) (M := 1-g) (fun a ha b hb => by
    linarith only [(hg a ha b hb).2])
  change g ≤ _ + L * B
  linarith only [hroot,htrial [] c f h,hf,mul_le_mul_of_nonneg_left hc hL]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# The cost of the next bit

The tangent to the harmonic term in `capital` has an explicit nonnegative
remainder. At a reveal its slope gives the exact leading price. When no
reveal occurs, the linear terms cancel between the two children.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private def grad (a b : ℝ) := 1/4 + b^2/(a+b)^2

private theorem cap_formula {a b d f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) :
    capital (a+d) (b+f) = capital a b + d*grad a b + f*grad b a -
      (b*d-a*f)^2/((a+b)^2*(a+d+(b+f))) := by
  unfold capital grad
  rw [add_comm b a]
  field_simp
  ring

private theorem cap_upper {a b d f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) :
    capital (a+d) (b+f) ≤ capital a b + d*grad a b + f*grad b a := by
  rw [cap_formula ha hb hd hf]
  exact sub_le_self _ (by positivity)

private theorem cap_lower {a b d s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hds : d ≤ s*a) (hs : 0 ≤ s) :
    capital a b + 2*d*grad a b - s^2*(a+b) ≤ capital (a+2*d) b := by
  have hh := cap_formula ha hb (show 0 ≤ 2*d by positivity) le_rfl
  simp only [add_zero,zero_mul,mul_zero,sub_zero] at hh
  rw [hh]
  apply sub_le_sub_left
  rw [div_le_iff₀ (by positivity)]
  have he : b*(2*d) ≤ s*(a+b)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hds hb.le,
      mul_nonneg hs (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  calc
    _ ≤ (s*(a+b)^2)^2 := pow_le_pow_left₀ (by positivity) he 2
    _ = s^2*(a+b)*((a+b)^2*(a+b)) := by ring
    _ ≤ _ := by gcongr; linarith

private theorem cap_comm (a b : ℝ) : capital a b = capital b a := by
  unfold capital
  rw [add_comm a b, mul_comm a b]

private theorem cap_mid {a b d f s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hds : d ≤ s*a) (hfs : f ≤ s*b) (hs : 0 ≤ s) :
    capital (a+d) (b+f) ≤
      (capital (a+2*d) b + capital a (b+2*f))/2 + s^2*(a+b) := by
  have h₀ := cap_upper ha hb hd hf
  have h₁ := cap_lower ha hb hd hds hs
  have h₂ := cap_lower hb ha hf hfs hs
  rw [cap_comm b a,cap_comm (b+2*f) a] at h₂
  linarith only [h₀,h₁,h₂]

private theorem cap_grad_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * grad a b ≤ (a+b)/4 := by
  unfold grad
  field_simp
  nlinarith only [mul_nonneg hb.le (sq_nonneg (a-b))]

theorem safeValue_comm (c i a b : ℝ) : safeValue c i a b = safeValue c i b a := by
  unfold safeValue
  rw [cap_comm a b, add_comm a b]

theorem safeValue_reveal {a b i r K : ℝ} (ha : 0 < a) (hb : 0 < b) (hi : 0 ≤ i)
    (hr : 0 ≤ r) (hK : 2 ≤ K) :
    let c := 3-4/K
    safeValue c (i+r*reserve K) (a+r*K*a) b ≤ safeValue c i a b +
      (r/c+10*(r*K)^2)*((a+r*K*a+b)/2) := by
  intro c
  have hK' : 0 < K := by linarith
  have hc : 0 < c := by
    dsimp [c]
    rw [sub_pos, div_lt_iff₀ hK']
    linarith
  have h₁ := cap_upper ha hb (show 0 ≤ r*K*a by positivity) le_rfl
  simp only [add_zero,zero_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (cap_grad_bound ha hb) (show 0 ≤ r*K by positivity)
  have he : reserve K = c*K/2 := by
    unfold reserve
    rw [max_eq_left (by linarith)]
    dsimp [c]
    field_simp
    ring
  have h₃ : (a+b)/2 * (r*reserve K)/c = r*K*((a+b)/4) := by
    rw [he]
    field_simp
    ring
  have h₄ : (a+b)/2 * (i+r*reserve K)/c ≤ (a+r*K*a+b)/2 * (i+r*reserve K)/c := by
    have hn : 0 ≤ reserve K := le_max_right _ _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  unfold safeValue
  have h₅ : 0 ≤ (r/c+10*(r*K)^2)*((a+r*K*a+b)/2) := by positivity
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅]

private theorem charge_mid {a b d f s r i j u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hds : d ≤ s*a) (hfs : f ≤ s*b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hj : 0 ≤ j) (h₁ : u ≤ 3*s) (h₂ : v ≤ 3*s)
    (huv : u+v ≤ 2*(j+r)) :
    ((a+2*d+b)/2*(i+u) + (a+(b+2*f))/2*(i+v))/2 ≤
      (a+d+(b+f))/2*(i+j) + (a+d+(b+f))/2*(r+3*s^2) := by
  have h₃ := mul_le_mul_of_nonneg_left huv (add_pos ha hb).le
  have h₄ := mul_le_mul_of_nonneg_left h₁ hd
  have h₅ := mul_le_mul_of_nonneg_left h₂ hf
  have h₆ := mul_le_mul_of_nonneg_left (add_le_add hds hfs) hs
  have h₇ := mul_nonneg (add_nonneg hd hf)
    (add_nonneg (add_nonneg hj hr) (show 0 ≤ 3*s^2 by positivity))
  linarith only [h₃,h₄,h₅,h₆,h₇]

theorem safeValue_mid {a b d f s r i j u v c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hds : d ≤ s*a) (hfs : f ≤ s*b) (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hj : 0 ≤ j) (h₁ : u ≤ 3*s) (h₂ : v ≤ 3*s)
    (huv : u+v ≤ 2*(j+r)) (hc : 1 ≤ c) :
    safeValue c (i+j) (a+d) (b+f) ≤
      (safeValue c (i+u) (a+2*d) b + safeValue c (i+v) a (b+2*f))/2 +
      (r/c+10*s^2)*((a+d+(b+f))/2) := by
  have hc' : 0 < c := by linarith
  have h₀ := cap_mid ha hb hd hf hds hfs hs
  have h₃ := div_le_div_of_nonneg_right
    (charge_mid (i := i) ha hb hd hf hds hfs hs hr hj h₁ h₂ huv) hc'.le
  have h₄ := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hc)
    (show 0 ≤ (a+d+(b+f))*s^2 by positivity)
  have h₅ := mul_le_mul_of_nonneg_right
    (show a+b ≤ a+d+(b+f) by linarith) (sq_nonneg s)
  have h₆ : 0 ≤ (a+d+(b+f))*s^2 := by positivity
  unfold safeValue
  simp only [div_eq_mul_inv] at h₀ h₃ ⊢
  linarith only [h₀,h₃,h₄,h₅,h₆]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# The sparse expected-work potential prices every terminal payment

The first term in the conditional square comes from sign uncertainty
even after revealing the rare sign. The residual square is bounded by
the Bayes loss for the smaller pair of survivor masses.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private theorem terminal_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M z : ℝ) :
    M^2 * (2*a*b/(a+b)) ≤ (a*(z-M)^2+b*(z+M)^2)/2 := by
  rw [← mul_div_assoc,div_le_iff₀ (add_pos ha hb)]
  linarith only [sq_nonneg ((a+b)*z - (a-b)*M)]

theorem lowerRisk_stop {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {J : ℕ} (hJ : 0 < J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (T : Tape) (z : ℝ) :
    lowerRisk e J t T ≤ prior t (fun a b => likelihood e a b T * (z-target e a b)^2) := by
  let V := (1-e)^2*(1-t^2)
  let M := (1-e)*t+e
  let u := baseline e true T
  let v := baseline e false T
  have h : M^2 * potentialAt e J T ≤ (u*(z-M)^2+v*(z+M)^2)/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (potentialAt_terminal he hJ T) (sq_nonneg M)) ?_
    apply (terminal_square (survivor_pos he J true T) (survivor_pos he J false T) M z).trans
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (survivor_le he J true T) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (survivor_le he J false T) (sq_nonneg _))) (by norm_num)
  let D := discount e T
  have hs (a b : Bool) :=
    mul_le_mul_of_nonneg_right (fair_dominance he a b T)
      (sq_nonneg (z-target e (sgnBool a) (sgnBool b)))
  have hp := mul_le_mul_of_nonneg_left (add_le_add (hs true true) (hs false false))
    (show 0 ≤ 1+t by linarith [ht.1])
  have hn := mul_le_mul_of_nonneg_left (add_le_add (hs false true) (hs true false))
    (sub_nonneg.mpr ht.2)
  simp only [sgnBool,ite_true,Bool.false_eq_true,ite_false] at hp hn
  change D*(V*((u+v)/2)+M^2*potentialAt e J T) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h _) (discount_nonneg he T))
  unfold V M u v prior
  unfold target at hp hn ⊢
  linarith only [hp,hn]

end ThresholdHC.SharpConstants.Sparse
end
