import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import ThresholdHC.SharpConstants.ClippedLower

/-!
# A uniform characteristic function expansion for a triangular array

The remainder is controlled by an arbitrarily small multiple of the
second moment and a compensating multiple of the fourth moment.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Real

private theorem clt_exp_bound {z : ℂ} (he : ‖Complex.exp z‖ = 1) :
    ‖Complex.exp z - (1 + z + z^2/2)‖ ≤ 4 * ‖z‖^3 := by
  rcases le_total ‖z‖ 1 with h|h
  · have hb := Complex.exp_bound' (x := z) (n := 3) (by norm_num; linarith)
    norm_num [Finset.sum_range_succ,Nat.factorial] at hb
    exact hb.trans (by linarith [pow_nonneg (norm_nonneg z) 3])
  · have hh := norm_sub_le (Complex.exp z) (1 + z + z^2/2)
    have h₁ := norm_add_le (1+z) (z^2/2)
    have h₂ := norm_add_le (1:ℂ) z
    rw [he] at hh
    norm_num [norm_div,norm_pow] at h₁
    rw [norm_one] at h₂
    have ha := mul_le_mul_of_nonneg_right h (sq_nonneg ‖z‖)
    nlinarith

private theorem clt_pointwise {δ : ℝ} (hd : 0 < δ) (u x : ℝ) :
    ‖Complex.exp (↑u * ↑x * Complex.I) -
      (↑(1 - u^2/2*x^2 : ℝ) + ↑x * ((u:ℂ)*Complex.I))‖ ≤
      4*δ*u^2*x^2 + 4/δ*u^4*x^4 := by
  let z := (u:ℂ) * x * Complex.I
  have he : ‖Complex.exp z‖ = 1 := by
    unfold z
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h : (↑(1 - u^2/2*x^2 : ℝ) + ↑x * ((u:ℂ)*Complex.I)) = 1+z+z^2/2 := by
    unfold z
    push_cast
    rw [mul_pow,Complex.I_sq]
    ring
  rw [h]
  refine (clt_exp_bound he).trans ?_
  have hsq : ‖z‖^2 = u^2*x^2 := by
    simp [z,mul_pow]
  have hb : 4*‖z‖^3 ≤ 4*δ*‖z‖^2 + 4/δ*‖z‖^4 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add,← mul_assoc δ (4/δ),mul_div_cancel₀ _ hd.ne']
    nlinarith only [sq_nonneg (δ*‖z‖-‖z‖^2),mul_nonneg hd.le (pow_nonneg (norm_nonneg z) 3)]
  refine hb.trans_eq ?_
  rw [show ‖z‖^4 = (‖z‖^2)^2 by ring,hsq]
  ring

theorem clt_charFun_error {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {Z : A → ℝ} (hz : Measurable Z)
    (hz2 : MemLp Z 2 μ) (hz4 : Integrable (fun x => Z x ^ 4) μ)
    (h0 : (∫ x, Z x ∂μ) = 0) {δ : ℝ} (hd : 0 < δ) (u : ℝ) :
    ‖charFun (μ.map Z) u - ↑(1-u^2/2*variance Z μ : ℝ)‖ ≤
      4*δ*u^2*variance Z μ + 4/δ*u^4*(∫ x, Z x^4 ∂μ) := by
  let f (x : A) := Complex.exp (↑u * ↑(Z x) * Complex.I)
  let g (x : A) := 1 - u^2/2*Z x^2
  let p (x : A) := (g x:ℂ) + ↑(Z x) * ((u:ℂ)*Complex.I)
  have hf : Integrable f μ := by
    apply (integrable_const (1:ℝ)).mono' (by unfold f;fun_prop)
    filter_upwards [] with x
    unfold f
    rw [←Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  have hg : Integrable g μ := (integrable_const _).sub (hz2.integrable_sq.const_mul _)
  have hi : Integrable (fun x => (Z x:ℂ) * ((u:ℂ)*Complex.I)) μ := (hz2.integrable (by norm_num)).ofReal.mul_const ((u:ℂ)*Complex.I)
  have hp : Integrable p μ := hg.ofReal.add hi
  have h2 : (∫ x, Z x^2 ∂μ) = variance Z μ := (variance_of_integral_eq_zero hz.aemeasurable h0).symm
  have he : (∫ x, p x ∂μ) = ↑(1-u^2/2*variance Z μ : ℝ) := by
    unfold p
    have hg' : Integrable (fun x => (g x:ℂ)) μ := hg.ofReal
    rw [integral_add hg' hi, integral_complex_ofReal, integral_mul_const,
      integral_complex_ofReal, h0]
    unfold g
    rw [integral_sub (integrable_const _) (hz2.integrable_sq.const_mul _),
      integral_const,probReal_univ,one_smul,integral_const_mul,h2]
    simp
  have hc : charFun (μ.map Z) u = ∫ x, f x ∂μ := by
    rw [charFun_apply_real,integral_map hz.aemeasurable (by fun_prop)]
  rw [hc,←he,←integral_sub hf hp]
  have hbound := norm_integral_le_of_norm_le
    ((hz2.integrable_sq.const_mul (4*δ*u^2)).add (hz4.const_mul (4/δ*u^4)))
    (f := fun x => f x - p x) (ae_of_all _ fun x => clt_pointwise hd u (Z x))
  refine hbound.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hz2.integrable_sq.const_mul _) (hz4.const_mul _),
    integral_const_mul,integral_const_mul,h2]

private theorem clt_power_diff {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖z^j-w^j‖ ≤ j * ‖z-w‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show z^(j+1)-w^(j+1) = (z^j-w^j)*z + w^j*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ]
    linarith only [mul_le_mul ih hz (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right (show ‖w‖ ^ j ≤ 1 from pow_le_one₀ (norm_nonneg w) hw) (norm_nonneg (z-w))]

theorem clt_power {ι : Type*} {l : Filter ι} {z : ι → ℂ} {j : ι → ℕ} {u : ℝ}
    (hu : 0 ≤ u) (hz : ∀ i, ‖z i‖ ≤ 1) (hj : Tendsto j l atTop)
    (h : Tendsto (fun i => (j i:ℂ)*(z i-1)) l (𝓝 (-(u:ℂ)))) :
    Tendsto (fun i => z i ^ j i) l (𝓝 (Complex.exp (-(u:ℂ)))) := by
  let w (n : ℕ) := 1 + (-(u:ℂ)) / n
  have hw : Tendsto (fun i => (w (j i))^(j i)) l (𝓝 (Complex.exp (-(u:ℂ)))) :=
    (Complex.tendsto_one_add_div_pow_exp _).comp hj
  have hdiff : Tendsto (fun i => z i ^ j i - (w (j i))^(j i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h' := (tendsto_sub_nhds_zero_iff.mpr h).norm
    rw [norm_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have hj' : Tendsto (fun i => (j i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hj
    filter_upwards [hj'.eventually (eventually_gt_atTop u)] with i hi
    change u < (j i:ℝ) at hi
    have hp : (0:ℝ) < j i := hu.trans_lt hi
    have hw' : ‖w (j i)‖ ≤ 1 := by
      have he : w (j i) = ↑(1-u/(j i) : ℝ) := by unfold w;push_cast;ring
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(div_lt_one hp).mpr hi,div_nonneg hu hp.le]
    refine (clt_power_diff (hz i) hw' (j i)).trans_eq ?_
    have hne : (j i:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have he : (j i:ℂ) * (z i - w (j i)) = (j i:ℂ)*(z i-1) - (-(u:ℂ)) := by
      unfold w
      field_simp
      ring
    rw [← he,norm_mul,Complex.norm_natCast]
  simpa only [zero_add, sub_add_cancel] using hdiff.add hw

end ThresholdHC.SharpConstants
end

/-!
# Deterministic-length central limit theorem for the triangular array

Each budget has its own one-call law and its own score. Within a row
the law on streams is the infinite product. Convergence of characteristic
functions implies weak convergence by Lévy's theorem.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Real

variable {A : Type*} [MeasurableSpace A] {ι : Type*} {l : Filter ι}

private theorem clt_scaled_error {μ : Measure A} [IsProbabilityMeasure μ]
    {Z : A → ℝ} (hz : Measurable Z) (hz2 : MemLp Z 2 μ)
    (hz4 : Integrable (fun x => Z x ^ 4) μ) (h0 : (∫ x, Z x ∂μ) = 0)
    {δ b : ℝ} (hd : 0 < δ) (hb : 0 < b) (j : ℕ) (t : ℝ) :
    ‖(j:ℂ)*(charFun (μ.map Z) ((√b)⁻¹ * t)-1) +
        ↑(t^2/2*(j*variance Z μ/b) : ℝ)‖ ≤
      4*δ*t^2*(j*variance Z μ/b) + 4/δ*t^4*(j*(∫ x, Z x^4 ∂μ)/b^2) := by
  let z := charFun (μ.map Z) ((√b)⁻¹ * t)
  have he : (j:ℂ)*(z-1) + ↑(t^2/2*(j*variance Z μ/b) : ℝ) =
      (j:ℂ)*(z - ↑(1-((√b)⁻¹*t)^2/2*variance Z μ : ℝ)) := by
    rw [mul_pow,inv_pow,Real.sq_sqrt hb.le]
    push_cast
    ring
  change ‖(j:ℂ)*(z-1) + _‖ ≤ _
  rw [he,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (clt_charFun_error hz hz2 hz4 h0 hd _)
    (Nat.cast_nonneg j)).trans_eq ?_
  rw [mul_pow,inv_pow,Real.sq_sqrt hb.le,mul_pow,inv_pow,
    show (√b)^4 = b^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hb.le]]
  ring

private theorem clt_sum_identity (μ : Measure A) [IsProbabilityMeasure μ]
    {Z : A → ℝ} (hz : Measurable Z) (j : ℕ) (b t : ℝ) :
    charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun ω => (∑ k ∈ range j, Z (ω k))/√b)) t =
      (charFun (μ.map Z) ((√b)⁻¹ * t))^j := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let X (k : ℕ) (ω : ℕ → A) := Z (ω k)
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ => Z) (fun _ => hz)
  have hm (k : ℕ) : Measurable (X k) := hz.comp (measurable_pi_apply k)
  have he (k : ℕ) : P.map (X k) = μ.map Z := by
    change P.map (Z ∘ fun ω => ω k) = _
    rw [← Measure.map_map hz (measurable_pi_apply k),Measure.infinitePi_map_eval]
  simp_rw [div_eq_inv_mul]
  have hs : AEMeasurable (fun ω => ∑ k ∈ range j, X k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hm k).aemeasurable
  rw [charFun_map_mul_comp hs,(hi.restrict _).charFun_map_fun_finsetSum_eq_prod
    (fun k _ => (hm k).aemeasurable)]
  simp [he]

theorem deterministic_charFun
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b j : ι → ℕ) (Z : ι → A → ℝ) (hz : ∀ i, Measurable (Z i))
    (hgood : ∀ᶠ i in l, 0 < b i ∧ MemLp (Z i) 2 (P i) ∧
      Integrable (fun x => Z i x ^ 4) (P i) ∧ (∫ x, Z i x ∂P i) = 0)
    {v : ℝ} (hv0 : 0 ≤ v)
    (hv : Tendsto (fun i => (j i:ℝ) * variance (Z i) (P i) / b i) l (𝓝 v))
    (hZ4 : Tendsto (fun i => (j i:ℝ) * (∫ x, Z i x ^ 4 ∂P i) / (b i:ℝ)^2) l (𝓝 0))
    (hj : Tendsto j l atTop) (t : ℝ) :
    Tendsto (fun i => charFun ((Measure.infinitePi (fun _ : ℕ => P i)).map
      (fun ω => (∑ k ∈ range (j i), Z i (ω k))/√(b i))) t)
      l (𝓝 (charFun (gaussianReal 0 (v.toNNReal)) t)) := by
  let z (i : ι) := charFun ((P i).map (Z i)) ((√(b i))⁻¹*t)
  let V (i : ι) := (j i:ℝ) * variance (Z i) (P i) / b i
  have he : Tendsto (fun i => (j i:ℂ)*(z i-1) + ↑(t^2/2*V i : ℝ)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/(1+4*t^2*v)
    have hd : 0 < δ := by unfold δ;positivity
    have hu : 4*δ*t^2*v + 4/δ*t^4*0 < ε := by
      have hh : δ*(1+4*t^2*v) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
    have hh := ((hv.const_mul (4*δ*t^2)).add (hZ4.const_mul (4/δ*t^4))).eventually
      (gt_mem_nhds hu)
    filter_upwards [hgood,hh] with i hi h
    rw [dist_zero_right]
    exact (clt_scaled_error (hz i) hi.2.1 hi.2.2.1 hi.2.2.2 hd
      (by exact_mod_cast hi.1 : 0 < (b i:ℝ)) (j i) t).trans_lt h
  have hv' : Tendsto (fun i => ↑(t^2/2*V i : ℝ) : ι → ℂ) l (𝓝 ↑(t^2/2*v : ℝ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hv.const_mul (t^2/2))
  have hz' : Tendsto (fun i => (j i:ℂ)*(z i-1)) l (𝓝 (-↑(t^2/2*v : ℝ))) := by
    simpa only [add_sub_cancel_right,zero_sub] using he.sub hv'
  have hn (i : ι) : ‖z i‖ ≤ 1 := by
    have := (hz i).aemeasurable (μ := P i)
    exact norm_charFun_le_one _
  have hx : charFun (gaussianReal 0 (v.toNNReal)) t = Complex.exp (-↑(t^2/2*v : ℝ)) := by
    rw [charFun_gaussianReal,Real.coe_toNNReal v hv0]
    congr 1
    push_cast
    ring
  rw [hx]
  simp_rw [clt_sum_identity _ (hz _)]
  exact clt_power (by positivity) hn hj hz'

/-- Lyapunov's fourth-moment condition in a form allowing a real-valued
budget parameter and a deterministic sample size depending on that budget. -/
theorem deterministic_clt [l.IsCountablyGenerated]
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b j : ι → ℕ) (Z : ι → A → ℝ) (hz : ∀ i, Measurable (Z i))
    (hgood : ∀ᶠ i in l, 0 < b i ∧ MemLp (Z i) 2 (P i) ∧
      Integrable (fun x => Z i x ^ 4) (P i) ∧ (∫ x, Z i x ∂P i) = 0)
    {v : ℝ} (hv0 : 0 ≤ v)
    (hv : Tendsto (fun i => (j i:ℝ) * variance (Z i) (P i) / b i) l (𝓝 v))
    (hZ4 : Tendsto (fun i => (j i:ℝ) * (∫ x, Z i x ^ 4 ∂P i) / (b i:ℝ)^2) l (𝓝 0))
    (hj : Tendsto j l atTop) :
    TendstoInDistribution (fun i (ω : ℕ → A) =>
      (∑ k ∈ range (j i), Z i (ω k))/√(b i)) l id
      (fun i => Measure.infinitePi (fun _ : ℕ => P i)) (gaussianReal 0 (v.toNNReal)) where
  forall_aemeasurable i := by
    exact ((Finset.measurable_fun_sum (range (j i)) (fun k _ =>
      (hz i).comp (measurable_pi_apply k))).div_const _).aemeasurable
  tendsto := by
    refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
    simp only [ProbabilityMeasure.coe_mk,Measure.map_id]
    exact (deterministic_charFun P b j Z hz hgood hv0 hv hZ4 hj t).comp hu

end ThresholdHC.SharpConstants
end

/-!
# Centering and scaling the deterministic block of completed calls

Centering costs at most a factor of sixteen in the fourth-moment bound.
Scaling the single-call score before applying the triangular-array CLT
also produces the desired Gaussian variance without a further mapping step.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter ProbabilityTheory Finset
open scoped Topology

variable {A : Type*} [MeasurableSpace A]

private theorem centered_fourth_bound {P : Measure A} [IsProbabilityMeasure P]
    {Z : A → ℝ} (hz : MemLp Z 2 P) (h4 : Integrable (fun x => Z x ^ 4) P) (a : ℝ) :
    let m := ∫ x, Z x ∂P
    Integrable (fun x => (a * (Z x - m)) ^ 4) P ∧
      (∫ x, (a * (Z x - m)) ^ 4 ∂P) ≤ (16*a^4) * ∫ x, Z x ^ 4 ∂P := by
  intro m
  have he : m^2 ≤ (∫ x, Z x ^ 2 ∂P) := by
    exact sub_nonneg.mp ((variance_eq_sub hz) ▸ variance_nonneg Z P)
  have hz2 : MemLp (fun x => Z x ^ 2) 2 P := by
    have hZ : AEStronglyMeasurable (fun x => Z x ^ 2) P := hz.aestronglyMeasurable.pow 2
    rw [memLp_two_iff_integrable_sq hZ]
    simpa only [← pow_mul, show 2 * 2 = 4 from rfl] using h4
  have he4 : m^4 ≤ (∫ x, Z x ^ 4 ∂P) := by
    have h := variance_nonneg (fun x => Z x ^ 2) P
    rw [variance_eq_sub hz2] at h
    change 0 ≤ (∫ x, (Z x ^ 2) ^ 2 ∂P) - _ at h
    simp only [← pow_mul, show 2 * 2 = 4 from rfl] at h
    nlinarith only [mul_self_le_mul_self (sq_nonneg m) he,h]
  have hu (z : ℝ) : (z - m)^4 ≤ 8*z^4 + 8*m^4 := by
    have hh : (z - m) ^ 2 ≤ 2 * (z ^ 2 + m ^ 2) := by nlinarith [sq_nonneg (z + m)]
    nlinarith only [mul_self_le_mul_self (sq_nonneg _) hh, sq_nonneg (z^2-m^2)]
  have hi : Integrable (fun x => 8*Z x^4 + 8*m^4) P :=
    (h4.const_mul 8).add (integrable_const _)
  have hc : Integrable (fun x => (Z x - m)^4) P := by
    refine hi.mono' ((hz.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 4)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hu _
  have h := integral_mono hc hi (fun x => hu (Z x))
  rw [integral_add (h4.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h
  simp only [mul_pow]
  refine ⟨hc.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm 16, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [h,he4]) (by positivity)

private theorem centered_limits {ι : Type*} {l : Filter ι}
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (s : ι → ℝ) (Z : ι → A → ℝ)
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ MemLp (Z i) 2 (P i) ∧
      Integrable (fun x => Z i x ^ 4) (P i))
    {a d : ℝ} (ha : 0 < a)
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hZ4 : Tendsto (fun i => (∫ x, Z i x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0))
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0)) :
    let j (i : ι) := ⌊(1/a)*b i/s i⌋₊
    let Y (i : ι) (x : A) := a * (Z i x - ∫ y, Z i y ∂P i)
    Tendsto j l atTop ∧
    Tendsto (fun i => (j i:ℝ) * variance (Y i) (P i) / b i) l (𝓝 (d*a)) ∧
    Tendsto (fun i => (j i:ℝ) * (∫ x, Y i x ^ 4 ∂P i) / (b i:ℝ)^2) l (𝓝 0) := by
  intro j Y
  have hg : ∀ᶠ i in l, 0 < b i ∧ 0 < s i := hgood.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have ht := window_scale b s hg hs
  have hj : Tendsto (fun i => (j i:ℝ)*s i/b i) l (𝓝 (1/a)) :=
    window_floor b s hg ht (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · have hh : Tendsto (fun i => s i / b i) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
      filter_upwards [hg] with i hi
      exact div_pos hi.2 (by exact_mod_cast hi.1)
    have h := (tendsto_inv_nhdsGT_zero.comp hh).const_mul_atTop
      (by positivity : 0 < 1 / a)
    apply tendsto_nat_floor_atTop.comp
    simpa only [Function.comp_def, inv_div, ← mul_div_assoc] using h
  · have h := hj.mul (hv.const_mul (a^2))
    rw [show 1/a*(a^2*d) = d*a by field_simp] at h
    refine h.congr' ?_
    filter_upwards [hgood] with i hi
    have hs' := hi.2.1
    unfold Y
    rw [variance_const_mul,variance_sub_const hi.2.2.1.aestronglyMeasurable]
    field_simp
  · have h := hj.mul (hZ4.const_mul (16*a^4))
    rw [mul_zero,mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun i => div_nonneg
        (mul_nonneg (by positivity) (integral_nonneg (fun x => by positivity))) (sq_nonneg _)) ?_
    filter_upwards [hgood] with i hi
    have hs' := hi.2.1
    have h₄ := (centered_fourth_bound hi.2.2.1 hi.2.2.2 a).2
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (j i))) (sq_nonneg _)).trans_eq
      (by field_simp)

/-- CLT for the centered deterministic block, with the asymptotic
cost coefficient included in the score normalization. -/
theorem budget_centered_clt {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (s : ι → ℝ) (Z : ι → A → ℝ) (hz : ∀ i, Measurable (Z i))
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ MemLp (Z i) 2 (P i) ∧
      Integrable (fun x => Z i x ^ 4) (P i))
    {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hZ4 : Tendsto (fun i => (∫ x, Z i x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0))
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0)) :
    TendstoInDistribution (fun i (ω : ℕ → A) =>
      a * ((∑ k ∈ range ⌊(1/a)*b i/s i⌋₊, (Z i (ω k) - ∫ x, Z i x ∂P i))/√(b i:ℝ)))
      l id (fun i => Measure.infinitePi (fun _ : ℕ => P i)) (gaussianReal 0 (d*a).toNNReal) := by
  let j (i : ι) := ⌊(1/a)*b i/s i⌋₊
  let Y (i : ι) (x : A) := a * (Z i x - ∫ y, Z i y ∂P i)
  obtain ⟨hj,hV,h4⟩ := centered_limits P b s Z hgood ha hv hZ4 hs
  have hh : ∀ᶠ i in l, 0 < b i ∧ MemLp (Y i) 2 (P i) ∧
      Integrable (fun x => Y i x ^ 4) (P i) ∧ (∫ x, Y i x ∂P i) = 0 := by
    filter_upwards [hgood] with i hi
    obtain ⟨hb,_,hz2,hz4⟩ := hi
    have hc : MemLp (fun x => Z i x - ∫ y, Z i y ∂P i) 2 (P i) := hz2.sub (memLp_const _)
    refine ⟨hb, hc.const_mul _, (centered_fourth_bound hz2 hz4 a).1, ?_⟩
    unfold Y
    rw [integral_const_mul, integral_sub (hz2.integrable (by norm_num)) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  have hm : ∀ i, Measurable (Y i) := fun i =>
    measurable_const.mul ((hz i).sub measurable_const)
  have hc := deterministic_clt P b j Y hm hh (mul_nonneg hd ha.le) hV h4 hj
  simpa only [Y, j, ← Finset.mul_sum, ← mul_div_assoc] using hc

end ThresholdHC.SharpConstants
end
