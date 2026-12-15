import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Information

/-!
# A finite-difference information bound for adaptive transcripts

Compare the mean output at opposite ends of a sign tilt. The mean value
theorem selects a common intermediate point. There the score is centered
and the information bound for each label applies. The quadratic form
avoids any strict positivity assumption on information or variance.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

private theorem transcript_slope {W L : Type*} [Fintype W] [Fintype L]
    (p X : W → ℝ) (z T : W → L → ℝ) (target : ℝ → ℝ)
    (u H J B R : ℝ) (hu : 0 < u) (huH : u*H < 1) (hJ : 0 ≤ J)
    (hp : ∀ w, 0 ≤ p w) (hz : ∀ w i, |z w i| ≤ H) (hT : ∀ w i, 0 ≤ T w i) :
    let P := fun (t : ℝ) w => p w*(∏ i, (1+t*z w i))
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w = 1) →
    (∀ t ∈ Ioo (-u) u, ∀ i,
      (∑ w, P t w/(1+t*z w i)*(z w i)^2) ≤ J*∑ w, P t w/(1+t*z w i)*T w i) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(∑ i, T w i) ≤ B) →
    (∀ t ∈ Ioo (-u) u, ∑ w, P t w*(X w-target t)^2 ≤ R) →
    ∀ a b : ℝ,
      2*a*b*(((∑ w, P u w * X w) - ∑ w, P (-u) w * X w)/(u - (-u))) ≤
        a^2*R + b^2*(B*J/(1-u*H)^2) := by
  intro P hm hprice hw hr a b
  have hpos (t : ℝ) (ht : t ∈ Ioo (-u) u) (w : W) (i : L) : 0 < 1+t*z w i :=
    (sub_pos.mpr huH).trans_le (tilt_factor_le (abs_lt.mpr ht).le (hz w i))
  have hP (t : ℝ) (ht : t ∈ Ioo (-u) u) (w : W) : 0 ≤ P t w :=
    mul_nonneg (hp w) (Finset.prod_nonneg (fun i _ => (hpos t ht w i).le))
  have hf := transcript_fisher p z u hpos hm
  let S := fun (t : ℝ) w => ∑ i, z w i/(1+t*z w i)
  let F (t : ℝ) := ∑ w, P t w * X w
  let D (t : ℝ) := ∑ w, P t w * S t w * X w
  have hd (t : ℝ) (ht : t ∈ Ioo (-u) u) : HasDerivAt F (D t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => ((hf t ht).1 w).mul_const (X w))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D (show -u < u by linarith)
    (by unfold F P; fun_prop) hd
  have center : ∑ w, P t w * S t w = 0 := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun w _ => (hf t ht).1 w)
    have hmass : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 t] (fun y => ∑ w, P y w) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact (hm y hy).symm
    exact (hsum.congr_of_eventuallyEq hmass).unique (hasDerivAt_const t 1)
  have info : ∑ w, P t w * (S t w)^2 ≤ B*J/(1-u*H)^2 := by
    have price (i : L) : (∑ w, P t w*((z w i)^2/(1+t*z w i)^2)) ≤
        J/(1-u*H)^2 * ∑ w, P t w*T w i := by
      have h := oneCoin_information (fun w => P t w/(1+t*z w i)) (fun w => z w i)
        (fun w => T w i) u H J t (abs_lt.mpr ht).le huH hJ
        (fun w => div_nonneg (hP t ht w) (hpos t ht w i).le)
        (fun w => hz w i) (fun w => hT w i) (hprice t ht i)
      simpa only [div_mul_cancel₀ _ (hpos t ht _ i).ne'] using h
    have agg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => price i)
    rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_comm (f := fun i w => P t w*T w i)] at agg
    simp only [← Finset.mul_sum] at agg
    rw [(hf t ht).2]
    apply agg.trans
    simpa only [div_mul_eq_mul_div, mul_comm J B] using
      mul_le_mul_of_nonneg_left (hw t ht) (show 0 ≤ J/(1-u*H)^2 by positivity)
  have hq := score_quadratic (P t) (fun w => X w - target t) (S t)
    R (B*J/(1-u*H)^2) (hP t ht) (hm t ht) center (hr t ht) info a b 0
  have he' : (∑ w, P t w * S t w * (X w - target t)) = D t := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, center, zero_mul, sub_zero, D]
  rw [he', he] at hq
  simpa [F] using hq

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {W L : Type*} [DecidableEq W] [DecidableEq L] [Fintype W] [Fintype L]
    {q : W → ℝ} {N K : W → L → ℕ} {b : L → ℕ}

theorem SamplingTree.mean_slope (tree : SamplingTree q N K b 1 0 0 univ)
    {h : Gap → ℝ} {H : ℝ} (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (X : W → ℝ) (B u R : ℝ) (hu : 0 < u) (huH : u*H < 1) :
    let P := fun (f : Gap → ℝ) w => q w*∏ j, wordLaw μ f (N w j) (K w j)
    let f := fun (t : ℝ) (d : Gap) => (1+t*h d)/2
    (∀ g : Gap → ℝ, Measurable g → (∀ d, g d ∈ Icc (0:ℝ) 1) →
      (∑ w, P g w*(∑ i, (N w i:ℝ))) ≤ B ∧
      (∑ w, P g w*(X w-signMean μ g)^2) ≤ R) →
    ∀ a c : ℝ, 2*a*c*(((∑ w, P (f u) w * X w) - ∑ w, P (f (-u)) w * X w)/(u-(-u))) ≤
      a^2*R + c^2*(B*oneCoinJ μ h/(1-u*H)^2) := by
  intro P f hr a c
  let p := fun w => q w*∏ j, wordProb μ (N w j) (K w j)
  let z := fun w i => wordPosterior μ h (N w i) (K w i)
  let T := fun w i => (N w i:ℝ)
  have hf (t) : Measurable (f t) := by unfold f; fun_prop
  have hvalid (t : ℝ) (ht : t ∈ Ioo (-u) u) : ∀ d, f t d ∈ Icc (0:ℝ) 1 :=
    tilt_sign_valid hb huH (abs_lt.mpr ht).le
  have hp (w) : 0 ≤ p w := mul_nonneg (tree.seed_nonneg zero_le_one w (mem_univ w))
    (prod_nonneg fun _ _ => wordProb_nonneg μ _ _)
  have he (t : ℝ) (w : W) :
      p w*(∏ i, (1+t*z w i)) = P (f t) w := by
    simp only [p,P,f,z,wordLaw_tilt μ hm hb,prod_mul_distrib,mul_assoc]
  have hJ : 0 ≤ oneCoinJ μ h :=
    (show 0 ≤ 4*(∫ d : Gap, (d:ℝ)*h d ∂μ)^2 by positivity).trans (oneCoinJ_one_flip μ hb)
  have hn (t : ℝ) (_ : t ∈ Ioo (-u) u) : ∑ w, p w*(∏ i, (1+t*z w i)) = 1 := by
    simp_rw [he]
    exact tree.normalized (wordLaw μ (f t)) (wordLaw_tilt_root μ hm hb t)
      (wordLaw_tilt_children μ hm hb t)
  have hprice (t : ℝ) (ht : t ∈ Ioo (-u) u) (i : L) :
      (∑ w, (p w*∏ j, (1+t*z w j))/(1+t*z w i)*(z w i)^2) ≤
        oneCoinJ μ h*∑ w, (p w*∏ j, (1+t*z w j))/(1+t*z w i)*T w i := by
    simp_rw [he]
    exact tree.mixed_price μ hb i t (wordLaw μ (f t))
      (fun n k => (sub_pos.mpr huH).trans_le
        (tilt_factor_le (abs_lt.mpr ht).le (wordPosterior_bound μ hb n k)))
      (wordLaw_tilt μ hm hb t) (wordLaw_tilt_children μ hm hb t)
  have hh := transcript_slope p X z T (fun t => signMean μ (f t)) u H (oneCoinJ μ h) B R
    hu huH hJ hp (fun _ _ => wordPosterior_bound μ hb _ _) (fun _ _ => Nat.cast_nonneg _)
    hn hprice (fun t ht => by simp_rw [he]; exact (hr _ (hf t) (hvalid t ht)).1)
    (fun t ht => by simp_rw [he]; exact (hr _ (hf t) (hvalid t ht)).2) a c
  simp_rw [he] at hh
  exact hh

end ThresholdHC.SharpConstants
end

/-!
# Universal variance–work product lower bound

A truncated prefix returns the conditional mean of X on completed leaves
and one half elsewhere. Its mean therefore equals the mean of X with
the same time cutoff. Dominated convergence at each of the two endpoint
laws suffices. Neither differentiability of the unbounded experiment nor
a uniform integrability hypothesis over the sign kernels is required.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem prefix_mean_eq {m : ℕ} {ν : Measure Ω} [IsProbabilityMeasure ν]
    (leaf : Ω → Fin m) (hl : Measurable leaf) (X : Ω → ℝ) (hX : Measurable X)
    (T : Ω → ℕ) (hT : Measurable T) (C : Fin m → ℝ) (Y : Fin m → Measure ℝ) (M : ℕ)
    (hwork : ∀ᵐ ω ∂ν, C (leaf ω) = min (T ω:ℝ) (M:ℝ))
    (hy : ∀ w, C w < M →
      (ν.restrict {ω | leaf ω = w}).map X = ν {ω | leaf ω = w} • Y w)
    (hi : Integrable X ν) :
    (∑ w, ν.real {ω | leaf ω = w} * (if C w < M then (∫ y, y ∂Y w) else 1/2)) =
      ∫ ω, if T ω < M then X ω else 1/2 ∂ν := by
  let A (w : Fin m) := {ω | leaf ω = w}
  let Z (ω : Ω) : ℝ := if T ω < M then X ω else 1/2
  have hs (w) : MeasurableSet (A w) := hl (measurableSet_singleton w)
  have hz : Integrable Z ν := by
    refine (hi.abs.add (integrable_const (1:ℝ))).mono'
      (hX.ite (measurableSet_lt hT measurable_const) measurable_const).aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    simp only [Z, Pi.add_apply]
    split
    · linarith
    · norm_num
      linarith [abs_nonneg (X ω)]
  have he (w) : ν.real (A w) * (if C w < M then (∫ y, y ∂Y w) else 1/2) =
      ∫ ω in A w, Z ω ∂ν := by
    have hc : ∀ᵐ ω ∂ν.restrict (A w), T ω < M ↔ C w < M := by
      filter_upwards [ae_restrict_of_ae hwork, ae_restrict_mem (hs w)] with ω hw hω
      change leaf ω = w at hω
      rw [← hω, hw]
      simp
    split
    next h =>
      have he : Z =ᵐ[ν.restrict (A w)] X := by
        filter_upwards [hc] with ω hw
        exact ite_eq_left (hw.mpr h)
      rw [integral_congr_ae he, ← integral_map (f := fun y : ℝ => y) hX.aemeasurable
        measurable_id.aestronglyMeasurable, hy w h, integral_smul_measure]
      rfl
    next h =>
      have he : Z =ᵐ[ν.restrict (A w)] (fun _ => 1/2) := by
        filter_upwards [hc] with ω hw
        exact ite_eq_right (mt hw.mp h)
      rw [integral_congr_ae he, setIntegral_const, smul_eq_mul]
  change (∑ w, ν.real (A w) * (if C w < M then (∫ y, y ∂Y w) else 1/2)) = ∫ ω, Z ω ∂ν
  simp_rw [he, ← integral_indicator (hs _)]
  rw [← integral_finsetSum _ (fun w _ => hz.indicator (hs w))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [sum_eq_single (leaf ω)]
  · simp [A,Set.indicator]
  · intro w _ hw; simp [A,Set.indicator,Ne.symm hw]
  · simp

private theorem prefix_mean_tendsto {ν : Measure Ω} [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (T : Ω → ℕ) (hX : Measurable X) (hT : Measurable T) (hi : Integrable X ν) :
    Tendsto (fun M : ℕ => ∫ ω, if T ω < M then X ω else (1:ℝ)/2 ∂ν) atTop
      (𝓝 (∫ ω, X ω ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω => |X ω|+1)
    (fun M => (hX.ite (measurableSet_lt hT measurable_const)
      measurable_const).aestronglyMeasurable) (hi.abs.add (integrable_const _)) ?_ ?_
  · intro M
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    split
    · linarith
    · norm_num
      linarith [abs_nonneg (X ω)]
  filter_upwards [] with ω
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (T ω)] with M hM
  exact (ite_eq_left hM).symm

private theorem product_integrable {ν : Measure Ω} {g : Ω → ℝ}
    (hg : Measurable g) (hn : ∀ x, 0 ≤ g x) {B : ℝ} (hB : 0 ≤ B)
    (h : (∫⁻ ω, ENNReal.ofReal (g ω) ∂ν) ≤ ENNReal.ofReal B) :
    Integrable g ν ∧ (∫ ω, g ω ∂ν) ≤ B := by
  have h₀ : 0 ≤ᵐ[ν] g := ae_of_all _ hn
  have hi : Integrable g ν := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal h₀).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h₀,ENNReal.ofReal_le_ofReal_iff hB] at h
  exact ⟨hi,h⟩

private theorem product_integrable_output {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X : Ω → ℝ} (hm : Measurable X) {θ : ℝ}
    (hx : Integrable (fun ω => (X ω-θ)^2) ν) : Integrable X ν := by
  apply (hx.add (integrable_const (θ^2+1))).mono' hm.aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs,abs_le]
  simp only [Pi.add_apply]
  constructor <;> nlinarith [sq_nonneg (X ω-θ+1/2),sq_nonneg (X ω-θ-1/2),
    sq_nonneg (θ+1/2),sq_nonneg (θ-1/2)]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {ν : (Gap → ℝ) → Measure Ω} {T : Ω → ℕ} {X : Ω → ℝ}
    (hp : HasAdaptivePrefixes μ ν T X) (hT : Measurable T) (hX : Measurable X)
    {W V : ℝ} (hW : 0 ≤ W) (hV : 0 ≤ V)
    (h : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      IsProbabilityMeasure (ν f) ∧ (∫ ω, X ω ∂ν f) = signMean μ f ∧
      (∫⁻ ω, ENNReal.ofReal (T ω:ℝ) ∂ν f) ≤ ENNReal.ofReal W ∧
      (∫⁻ ω, ENNReal.ofReal ((X ω-signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal V)

include hp hT hX hW hV h in
private theorem prefix_tilt_slope {g : Gap → ℝ} {H : ℝ} (hm : Measurable g) (hb : ∀ d, |g d| ≤ H)
    {u : ℝ} (hu : 0 < u) (huH : u*H < 1) (a c : ℝ) :
    2*a*c*((∫ d, g d ∂μ)/2) ≤ a^2*V + c^2*(W*oneCoinJ μ g/(1-u*H)^2) := by
  let f (t : ℝ) (d : Gap) := (1+t*g d)/2
  let E (M : ℕ) (s : Gap → ℝ) := ∫ ω, if T ω < M then X ω else (1:ℝ)/2 ∂ν s
  have ht (t : ℝ) (ht : |t| ≤ u) : Tendsto (fun M => E M (f t)) atTop
      (𝓝 (1/2+t*((∫ d, g d ∂μ)/2))) := by
    obtain ⟨hν,he,_,hr⟩ := h (f t) (by unfold f; fun_prop) (tilt_sign_valid hb huH ht)
    obtain ⟨hi,_⟩ := product_integrable (by fun_prop)
      (fun ω => sq_nonneg (X ω-signMean μ (f t))) hV hr
    rw [← tilt_sign_mean μ hm hb t]
    change Tendsto _ _ (𝓝 (signMean μ (f t)))
    rw [← he]
    exact prefix_mean_tendsto X T hX hT (product_integrable_output hX hi)
  have hl := (((ht u (abs_of_pos hu).le).sub
    (ht (-u) (by rw [abs_neg,abs_of_pos hu]))).div_const (u-(-u))).const_mul (2*a*c)
  rw [show (1/2+u*((∫ d, g d ∂μ)/2) - (1/2+(-u)*((∫ d, g d ∂μ)/2))) / (u-(-u)) =
      (∫ d, g d ∂μ)/2 by rw [div_eq_iff (by linarith : u-(-u) ≠ 0)]; ring] at hl
  have hr : Tendsto (fun M : ℕ => a^2*(V + W/(4*M)) + c^2*(W*oneCoinJ μ g/(1-u*H)^2))
      atTop (𝓝 (a^2*V + c^2*(W*oneCoinJ μ g/(1-u*H)^2))) := by
    have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (show (0:ℝ)<4 by norm_num)
    simpa using (((hd.const_div_atTop W).const_add V).const_mul (a^2)).add_const
      (c^2*(W*oneCoinJ μ g/(1-u*H)^2))
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  obtain ⟨m,l,q,N,K,b,leaf,Y,tree,hL,ha⟩ := hp M hM
  let C := fun w => ∑ i, (N w i:ℝ)
  let Z := fun w => if C w < M then (∫ y, y ∂Y w) else 1/2
  let P := fun (s : Gap → ℝ) w => q w * ∏ j, wordLaw μ s (N w j) (K w j)
  have HH (s : Gap → ℝ) (hs : Measurable s) (hv : ∀ d, s d ∈ Icc (0:ℝ) 1) :
      ((∑ w, P s w*C w) ≤ W ∧
        (∑ w, P s w*(Z w-signMean μ s)^2) ≤ V + W/(4*M)) ∧
      (∑ w, P s w * Z w) = E M s := by
    obtain ⟨hν,_,hw,hv'⟩ := h s hs hv
    obtain ⟨ht',hy⟩ := ha s hs hv
    obtain ⟨hwi,hwb⟩ := product_integrable (by fun_prop)
      (fun ω => Nat.cast_nonneg (T ω)) hW hw
    obtain ⟨hri,hrb⟩ := product_integrable (by fun_prop)
      (fun ω => sq_nonneg (X ω-signMean μ s)) hV hv'
    have heq (w) : P s w = (ν s).real {ω | leaf ω = w} := (hy w).1.symm
    simp_rw [heq]
    exact ⟨prefix_truncation (ν := ν s) leaf hL X hX T C Y M (by exact_mod_cast hM) ht'
        (fun w => (hy w).2) (signMean μ s) (signMean_mem μ hs hv)
        W V hwi hri hwb hrb (by intro w; unfold C; positivity),
      prefix_mean_eq leaf hL X hX T hT C Y M ht' (fun w => (hy w).2)
        (product_integrable_output hX hri)⟩
  have hf (t) : Measurable (f t) := by unfold f; fun_prop
  have hb' (t : ℝ) (h' : |t| ≤ u) := HH (f t) (hf t) (tilt_sign_valid hb huH h')
  rw [← (hb' u (abs_of_pos hu).le).2, ← (hb' (-u) (by rw [abs_neg,abs_of_pos hu])).2]
  exact tree.mean_slope μ hm hb Z W u (V+W/(4*M)) hu huH
    (fun s hs hv => (HH s hs hv).1) a c

private theorem product_quadratic {m V I : ℝ} (hv : 0 ≤ V)
    (h : ∀ a c : ℝ, 2*a*c*(m/2) ≤ a^2*V + c^2*I) :
    m^2 ≤ 4*V*I := by
  rcases hv.eq_or_lt with rfl | hv
  · linarith only [h (I+1) m]
  apply le_of_mul_le_mul_left _ hv
  linarith only [h m (2*V)]

include hp hT hX hW hV h in
/-- Directional lower bound for globally unbiased adaptive estimation.
The derivative inequality survives passage to arbitrary finite-mean
stopping times even if the estimator takes unbounded real values. -/
theorem HasAdaptivePrefixes.unbiased_direction {g : Gap → ℝ} {H : ℝ}
    (hm : Measurable g) (hb : ∀ d, |g d| ≤ H) :
    (∫ d, g d ∂μ)^2 ≤ 4*V*W*oneCoinJ μ g := by
  rw [mul_assoc (4*V)]
  apply product_quadratic hV
  intro a c
  let D (u : ℝ) := a^2*V + c^2*(W*oneCoinJ μ g/(1-u*H)^2)
  have hd : Tendsto D (𝓝[>] 0) (𝓝 (a^2*V + c^2*(W*oneCoinJ μ g))) := by
    have hc : ContinuousAt D 0 := by
      unfold D
      fun_prop (disch := norm_num)
    simpa [D] using hc.continuousWithinAt (s := Ioi (0:ℝ)) |>.tendsto
  refine ge_of_tendsto hd ?_
  have huH : ∀ᶠ u in 𝓝[>] (0:ℝ), u*H < 1 := by
    have hu : Tendsto (fun u : ℝ => u*H) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        ((continuous_id.mul continuous_const).tendsto (0:ℝ)) :
          Tendsto (fun x : ℝ => x*H) (𝓝[>] 0) (𝓝 (0*H)))
    exact hu.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,huH] with u hu ht
  exact prefix_tilt_slope μ hp hT hX hW hV h hm hb hu ht a c

include hp hT hX hW hV h in
/-- Every unbiased adaptive procedure with uniform variance bound V and
uniform expected work bound W pays at least the one-coin dual product.
No assumption on the inverse moment or positivity of either budget is needed. -/
theorem HasAdaptivePrefixes.unbiased_product :
    oneCoinDual μ ≤ ENNReal.ofReal (V*W) := by
  unfold oneCoinDual
  apply iSup_le
  rintro ⟨g,hm,H,hb⟩
  have he := hp.unbiased_direction μ hT hX hW hV h hm hb
  change ENNReal.ofReal ((∫ d, g d ∂μ)^2) / (4 * ENNReal.ofReal (oneCoinJ μ g)) ≤ _
  rw [ENNReal.div_le_iff_le_mul (.inr ENNReal.ofReal_ne_top) (.inl (by finiteness)),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg hV hW)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [he])

end ThresholdHC.SharpConstants
end
