import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Recovering the second moment from a normal limit

Bounded continuous cutoffs pass to the distributional limit. The limit
of their Gaussian expectations gives the lower bound on the second moment,
which can then be paired with the uniform risk upper bound.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Filter ProbabilityTheory BoundedContinuousFunction
open scoped Topology

private theorem normal_truncated_second {v : ℝ} (hv : 0 ≤ v) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, min (x^2) (n:ℝ) ∂gaussianReal 0 v.toNNReal)
      atTop (𝓝 v) := by
  have hm : MemLp id 2 (gaussianReal 0 v.toNNReal) :=
    memLp_id_gaussianReal' 2 (by simp)
  have he : (∫ x : ℝ, x^2 ∂gaussianReal 0 v.toNNReal) = v := by
    have hh := variance_eq_sub hm
    simpa only [variance_id_gaussianReal, Real.coe_toNNReal _ hv, id_eq, Pi.pow_apply,
      integral_id_gaussianReal, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] using hh.symm
  conv_rhs => rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ => x^2)
    (fun n => by fun_prop) hm.integrable_sq (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (x^2))] with n hn
    exact (min_eq_left hn).symm

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
  {X : (i : ι) → Ω i → ℝ} {v : ℝ}

/-- Lower semicontinuity of the second moment at a centered Gaussian limit. -/
theorem second_moment_lower_of_normal_limit (hv : 0 ≤ v)
    (h : TendstoInDistribution X l id P (gaussianReal 0 v.toNNReal))
    (hI : ∀ᶠ i in l, Integrable (fun ω => (X i ω)^2) (P i))
    (c : ℝ) (hc : c < v) :
    ∀ᶠ i in l, c < ∫ ω, (X i ω)^2 ∂P i := by
  obtain ⟨n,hn⟩ := ((normal_truncated_second hv).eventually (lt_mem_nhds hc)).exists
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (x^2) (n:ℝ), by fun_prop⟩ n (by
      intro x y
      change dist (min (x^2) (n:ℝ)) (min (y^2) (n:ℝ)) ≤ _
      rw [Real.dist_eq, abs_le]
      have h₀ (z : ℝ) : 0 ≤ min (z^2) (n:ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg _)
      constructor <;> linarith only [h₀ x, h₀ y, min_le_right (x^2) (n:ℝ),
        min_le_right (y^2) (n:ℝ)])
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h f
  filter_upwards [hI, ht.eventually (lt_mem_nhds hn)] with i hi hi'
  have hf : Integrable (fun ω => f (X i ω)) (P i) := by
    refine (integrable_const (n:ℝ)).mono'
      (f.continuous.measurable.comp_aemeasurable (h.forall_aemeasurable i)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    change ‖min ((X i ω)^2) (n:ℝ)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
    exact min_le_right _ _
  exact hi'.trans_le (integral_mono hf hi (fun _ => min_le_left _ _))

/-- A matching upper bound and the central limit theorem determine the
limiting second moment, even on varying probability spaces. -/
theorem second_moment_of_normal_limit (hv : 0 ≤ v)
    (h : TendstoInDistribution X l id P (gaussianReal 0 v.toNNReal))
    (hI : ∀ᶠ i in l, Integrable (fun ω => (X i ω)^2) (P i))
    (hU : ∀ ε : ℝ, v < ε → ∀ᶠ i in l, (∫ ω, (X i ω)^2 ∂P i) < ε) :
    Tendsto (fun i => ∫ ω, (X i ω)^2 ∂P i) l (𝓝 v) :=
  tendsto_order.mpr ⟨second_moment_lower_of_normal_limit hv h hI, hU⟩

end ThresholdHC.SharpConstants
end
