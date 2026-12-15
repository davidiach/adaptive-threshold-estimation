import ThresholdHC.SharpConstants.FiveCoins

/-!
# Strict upper certificates before taking the five-flip supremum

Take separate minima of the two continuous deficits for the known-law
strategy, including the switch point in both closed intervals. This
retains a single strictly positive margin over the whole budget window.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five
open Set MeasureTheory
open ThresholdHC.Tier6 (Gap clippedGap modulus)

private theorem margin {a b C : ℝ} (hab : a ≤ b) (z : ℝ → Pay)
    (hc : Continuous (fun t => P t (z t)))
    (h : ∀ t ∈ Icc a b, P t (z t) < C^2 * (1-slope*t)^2) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc a b, P t (z t) + e ≤ C^2 * (1-slope*t)^2 := by
  let f (t : ℝ) := C^2 * (1-slope*t)^2 - P t (z t)
  have hf : Continuous f := by unfold f;fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf.continuousOn
  refine ⟨f x,sub_pos.mpr (h x hx),fun t ht => ?_⟩
  have hh : f x ≤ f t := hm ht
  exact add_le_of_le_sub_left hh

theorem uniform_deficit :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0:ℝ) 1,
      P t (known t) + e ≤ knownHi^2*(1-slope*t)^2 ∧
      P t common + e ≤ commonHi^2*(1-slope*t)^2 := by
  obtain ⟨e,he,h₁⟩ := margin (C := knownHi) (by norm_num : (0:ℝ) ≤ 1/40) linear
    (by unfold P linear;fun_prop) (fun t ht => by
      have hh := (upper_bounds slope_bounds.2 ht.1 (by linarith [ht.2])).1
      rwa [known,ite_eq_left ht.2] at hh)
  obtain ⟨d,hd,h₂⟩ := margin (C := knownHi) (by norm_num : (1:ℝ)/40 ≤ 1) (fun _ => large)
    (by unfold P;fun_prop) (fun t ht => by
      rcases ht.1.eq_or_lt with h|h
      · rw [← h]
        have hs : 1 - slopeHi*(1/40) ≤ 1 - slope*(1/40) := by
          linarith only [slope_bounds.2]
        refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num [slopeHi]) hs 2) (sq_nonneg _))
        norm_num [large,P,knownHi,slopeHi]
      · have hh := (upper_bounds slope_bounds.2 (by linarith : 0 ≤ t) ht.2).1
        rwa [known,ite_eq_right (not_le.mpr h)] at hh)
  obtain ⟨u,hu,h₃⟩ := margin (C := commonHi) zero_le_one (fun _ => common)
    (by unfold P;fun_prop) (fun _ ht => (upper_bounds slope_bounds.2 ht.1 ht.2).2)
  refine ⟨min (min e d) u,lt_min (lt_min he hd) hu,fun t ht =>
    ⟨?_,(add_le_add_right (min_le_right _ _) _).trans (h₃ t ht)⟩⟩
  unfold known
  split_ifs with h
  · exact (add_le_add_right ((min_le_left _ _).trans (min_le_left _ _)) _).trans
      (h₁ t ⟨ht.1,h⟩)
  · exact (add_le_add_right ((min_le_left _ _).trans (min_le_right _ _)) _).trans
      (h₂ t ⟨le_of_not_ge h,ht.2⟩)

theorem strict_upper :
    ∃ e : ℝ, 0 < e ∧ ∀ (μ : Measure Gap) [IsProbabilityMeasure μ]
      (q : Gap → ℝ), Measurable q → (∀ d, q d ∈ Icc (0:ℝ) 1) →
      ∀ B : ℝ, 5 ≤ B → B < 6 →
      let ω := modulus μ (1/Real.sqrt B)
      treeRisk μ q (known (mass μ slope)) ≤ (knownHi^2-e)*ω^2 ∧
      treeRisk μ q common ≤ (commonHi^2-e)*ω^2 := by
  obtain ⟨e,he,ht⟩ := uniform_deficit
  refine ⟨e,he,?_⟩
  intro μ _ q hq hb B hB hB' ω
  have ha : 0 < slope := lt_of_lt_of_le (by norm_num [slopeLo]) slope_bounds.1
  have ha' : slope ≤ 1/5 := slope_bounds.2.trans (by norm_num [slopeHi])
  obtain ⟨hl,hu⟩ := mass_bounds μ ha ha'
  have hm : Measurable (fun d => 2*q d-1) := by fun_prop
  have hm' (d : Gap) : |2*q d-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hb d).1,(hb d).2]
  have hw : 1-slope*mass μ slope = modulus μ (1/Real.sqrt 6) := by
    rw [mass_modulus μ ha ha',show (1-slope)/2 = 1/Real.sqrt 6 by unfold slope; ring]
  have h₀ (x : ℝ) (hx : 0 ≤ x) (d : Gap) : 0 ≤ clippedGap x d :=
    le_min zero_le_one (div_nonneg hx d.property.1.le)
  have hi : Integrable (clippedGap (1/Real.sqrt B)) μ :=
    Integrable.of_mem_Icc 0 1 (by unfold clippedGap;fun_prop)
      (ae_of_all _ fun d => ⟨h₀ _ (by positivity) d,min_le_left _ _⟩)
  have hω : ω ≤ 1 := by
    have hh := integral_mono hi (integrable_const (1:ℝ)) (fun d => min_le_left _ _)
    simpa [ω,modulus] using hh
  have hω' : modulus μ (1/Real.sqrt 6) ≤ ω := by
    refine integral_mono_of_nonneg (ae_of_all _ (h₀ _ (by positivity))) hi
      (ae_of_all _ fun d => min_le_min le_rfl (div_le_div_of_nonneg_right ?_ d.property.1.le))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hB'.le)
  have hx := pow_le_pow_left₀ (integral_nonneg (h₀ _ (by positivity))) hω' 2
  have hd := mul_le_of_le_one_right he.le
    (pow_le_one₀ (show 0 ≤ ω from integral_nonneg (h₀ _ (by positivity))) hω (n := 2))
  have h (z : Pay) (hz : Feasible z (mass μ slope)) (C : ℝ)
      (hc : P (mass μ slope) z + e ≤ C^2*(1-slope*mass μ slope)^2) :
      treeRisk μ q z ≤ (C^2-e)*ω^2 := by
    rw [hw] at hc
    rw [treeRisk_eq μ hq hb]
    apply (endpoint_law μ ha ha' hm hm' hz).trans
    linarith only [hc,hd,mul_le_mul_of_nonneg_left hx (sq_nonneg C)]
  exact ⟨h _ (known_feasible hl) _ (ht _ ⟨hl,hu⟩).1,h _ (common_feasible hu) _ (ht _ ⟨hl,hu⟩).2⟩

end ThresholdHC.SharpConstants.Five
end
