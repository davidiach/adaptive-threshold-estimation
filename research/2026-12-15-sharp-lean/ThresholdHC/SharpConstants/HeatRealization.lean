import ThresholdHC.SharpConstants.HeatPaths
import ThresholdHC.SharpConstants.HeatTransfer
import ThresholdHC.SharpConstants.HeatUpper
import ThresholdHC.SharpConstants.Mixtures

/-! # The finite hard-budget implementation of a realized heat call -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory
open ThresholdHC.Tier6 (Gap signMean)

theorem heat_hard_tree_risk_of_call (μ : Measure Gap) [IsProbabilityMeasure μ]
    {B R : ℝ} (hB : 4 ≤ B) (hR : 0 ≤ R) {S : Type*}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (σ : Measure S) [IsProbabilityMeasure σ]
    (C : S × (ℕ → Bool) → ℕ) (Z : S × (ℕ → Bool) → ℝ)
    (hm : Measurable C) (hZ : Measurable Z)
    (hc : ∀ x, 1 ≤ C x) (hN : ∀ x, C x ≤ ⌊B⌋₊/4)
    (hp : ∀ s x y, (∀ j < C (s,x), x j = y j) → C (s,y) = C (s,x) ∧ Z (s,y) = Z (s,x))
    (h : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      (σ.prod (binaryTapeLaw μ q)).map (fun x => ((C x:ℝ), Z x)) = heatCallLaw μ q (⌊B⌋₊/4))
    (hv : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      heatRiskSq μ q B ≤ R) : R ∈ hardTreeRiskSet μ B := by
  refine completed_seed_hard_tree_risk μ σ C Z hc hp (Nat.floor_le (by linarith : 0 ≤ B))
    (fun z => max 0 (min 1 (z + 1/2))) hR ?_
  intro q hq hq'
  let _ := binaryTapeLaw_probability μ hq
  exact (heat_completed_risk_map hm hZ hc hN (h q hq hq') ⌊B⌋₊ (signMean μ q)).trans_le
    (hv q hq hq')

end ThresholdHC.SharpConstants
end

/-!
# Realizing the capped heat estimator by an observable hard-budget tree

Natural exits and the unpaid cap event are disjoint, including on the
last row. On each event the private seed mass times the one-coin word
mass gives the observable cost-score law. This law is the one used in
the completed-call risk calculation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open scoped Classical
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool
variable {N : ℕ}

theorem heatFirst_event (x : Tape) (j : ℕ) :
    {s : HeatSeed N | heatFirst s x = j} = heatActive x j \ heatActive x (j+1) := by
  ext s
  simp only [Set.mem_ofPred_eq,Set.mem_sdiff,heatActive_iff]
  omega

theorem heatFirst_mass (x : Tape) {j : ℕ} (hj : j < N) :
    (heatSeedLaw N).real {s | heatFirst s x = j} =
      heatSurvive x j - heatSurvive x (j+1) := by
  let _ := heatSeedLaw_probability N
  have hs : heatActive (N := N) x (j+1) ⊆ heatActive x j :=
    fun s h => (heatActive_iff s x j).mpr ((Nat.le_succ j).trans ((heatActive_iff s x _).mp h))
  rw [heatFirst_event, measureReal_sdiff hs (Set.toFinite _).measurableSet,
    heatActive_mass x hj.le, heatActive_mass x hj]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq in
private theorem heatTape_stop_expectation (g : ℝ × ℝ → ℝ) (j : ℕ) (hj : j < N) :
    let ν := (heatSeedLaw N).prod (binaryTapeLaw μ q)
    let L := fun a : HeatSeed N × (Tape) =>
      if heatFirst a.1 a.2 = j then
        g ((j:ℝ)+1,heatPay (j+1) (heatHeads a.2 (j+1)) (j+1-heatHeads a.2 (j+1))) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = heatWords (j+1) (heatStop 0 j)
      (fun u v => wordLaw μ q (j+1) u * g ((j:ℝ)+1, heatPay (j+1) u v)) := by
  let A := fun x => heatActive (N := N) x j \ heatActive x (j+1)
  have ha (x y : Tape) (h : ∀ i < j+1, x i = y i) : A x = A y := by
    unfold A
    rw [heatActive_congr (N := N)
      (fun i (hi : i < j) => h i (by omega)),heatActive_congr (N := N) h]
  have he := heatTape_integral_prefix μ hm hq (j+1) A ha
    (fun u v => g ((j:ℝ)+1,heatPay (j+1) u v))
  have hA (x) : A x = {s | heatFirst s x = j} := (heatFirst_event x j).symm
  have ee (s : HeatSeed N) (x : Tape) : s ∈ A x ↔ heatFirst s x = j := by rw [hA]; rfl
  have hmass (x) : (heatSeedLaw N).real (A x) =
      heatSurvive x j - heatSurvive x (j+1) := by rw [hA,heatFirst_mass x hj]
  simpa only [ee,hmass,← heat_sum_stop] using he

include hm hq in
private theorem heatTape_cap_expectation (g : ℝ × ℝ → ℝ) (N : ℕ) :
    let ν := (heatSeedLaw N).prod (binaryTapeLaw μ q)
    let L := fun a : HeatSeed N × (Tape) => if N ≤ heatFirst a.1 a.2 then g (N,0) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = heatWords N (heatLive 0 N)
      (fun u _ => wordLaw μ q N u * g ((N:ℝ),0)) := by
  have he := heatTape_integral_prefix μ hm hq N (fun x => heatActive (N := N) x N)
    (fun _ _ h => heatActive_congr h) (fun _ _ => g (N,0))
  simpa only [heatActive_iff,heatActive_mass _ (le_refl N),← heat_sum_live] using he

include hm hq in
theorem heatTape_expectation (N : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ a, g ((heatTapeCost N a:ℝ),heatTapeScore N a) ∂(heatSeedLaw N).prod (binaryTapeLaw μ q)) =
    ∫ y, g y ∂heatCallLaw μ q N := by
  have exit (j : ℕ) (hj : j ∈ range N) := heatTape_stop_expectation μ hm hq g j (mem_range.mp hj)
  have cap := heatTape_cap_expectation μ hm hq g N
  have part (a : HeatSeed N × (Tape)) := heatTape_partition g a.1 a.2
  simp only [Prod.mk.eta] at part
  simp_rw [part]
  rw [integral_add (integrable_finsetSum _ (fun j hj => (exit j hj).1)) cap.1,
      integral_finsetSum _ (fun j hj => (exit j hj).1),cap.2,
      heatCallLaw_word μ hm hq N g]
  exact congrArg (· + _) (sum_congr rfl fun j hj => (exit j hj).2)

include hm hq in
theorem heatTape_map (N : ℕ) :
    ((heatSeedLaw N).prod (binaryTapeLaw μ q)).map
      (fun a => ((heatTapeCost N a:ℝ),heatTapeScore N a)) = heatCallLaw μ q N := by
  let _ := heatSeedLaw_probability N
  let _ := binaryTapeLaw_probability μ hm
  let _ := heatCallLaw_probability μ q hm hq N
  have hc : Measurable (fun a => (heatTapeCost N a:ℝ)) :=
    (measurable_from_nat (f := fun n => (n:ℝ))).comp (measurable_heatTape N).1
  have hf : Measurable (fun a => ((heatTapeCost N a:ℝ),heatTapeScore N a)) :=
    hc.prodMk (measurable_heatTape N).2
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← integral_indicator_one hs,← integral_indicator_one hs,
      integral_map (f := s.indicator (1 : ℝ × ℝ → ℝ)) hf.aemeasurable (measurable_one.indicator hs).aestronglyMeasurable]
  exact heatTape_expectation μ hm hq N _

/-- Uniform risk control for completed heat calls is attainable by a
single randomized sampling tree whose every execution respects B. -/
theorem heat_hard_tree_risk (μ : Measure Gap) [IsProbabilityMeasure μ]
    {B R : ℝ} (hB : 4 ≤ B) (hR : 0 ≤ R)
    (h : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      heatRiskSq μ q B ≤ R) : R ∈ hardTreeRiskSet μ B := by
  let N := ⌊B⌋₊/4
  have hN : 0 < N := by
    have h₄ : 4 ≤ ⌊B⌋₊ := Nat.le_floor (by simpa using hB)
    unfold N
    omega
  let _ := heatSeedLaw_probability N
  exact heat_hard_tree_risk_of_call μ hB hR (heatSeedLaw N) (heatTapeCost N) (heatTapeScore N)
    (measurable_heatTape N).1 (measurable_heatTape N).2 (heatTapeCost_pos hN)
    heatTapeCost_le heatTape_stopped (fun _ hq hb => heatTape_map μ hq hb N) h

end ThresholdHC.SharpConstants
end

/-!
# Sharp limits for uniform gaps

The all-word bound in this case is a consequence of the exact identity
between the uncut signed reciprocal-drift posterior and the heat table.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem critical_limits_of_posterior
    (hinf : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))
    (hpost : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ r : ℝ, 0 < r → r < τ → ∀ n k : ℕ, 0 < n → k ≤ n →
        |wordPosterior μ (bandDirection r τ) n k| ≤ (1/davisAlpha+ε)*√n) :
    Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => prefixMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) :=
  critical_limits_of_bounds μ hinf hpos hdyad hpost (heat_hard_tree_risk μ)

/-- The only distributional assumption is the uniform gap CDF. -/
theorem uniform_critical_limits (hu : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → gapCDF μ x = 2*x) :
    Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => prefixMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) := by
  obtain ⟨hi,hp,hd⟩ := uniform_gap_critical μ hu
  exact critical_limits_of_posterior μ hi hp hd (uniform_posterior_bound μ hu)

/-- No unspecified measures, estimators, asymptotic conditions or constants. -/
theorem uniform_critical_explicit :
    let ν := (2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume
    let ω := fun B : ℝ => (2 + log (B/4)) / √B
    Tendsto (fun B => prefixMinimax ν B / ω B) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax ν B / ω B) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst ν B / ω B) atTop (𝓝 (davisAlpha/4)) := by
  intro ν ω
  let _ : IsProbabilityMeasure ν := uniform_gap_probability
  have he (f : ℝ → ℝ) :
      (fun B => f B / modulus ν (1/√B)) =ᶠ[atTop] (fun B => f B / ω B) := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with B hB
    rw [modulus_uniform ν uniform_gap_cdf hB]
  obtain ⟨_,hp,hh,hw⟩ := uniform_critical_limits ν uniform_gap_cdf
  exact ⟨hp.congr' (he _), hh.congr' (he _), hw.congr' (he _)⟩

end ThresholdHC.SharpConstants
end
