import ThresholdHC.SharpConstants.BridgePrefixes
import ThresholdHC.SharpConstants.HeatUniversal
import ThresholdHC.SharpConstants.FiveExact
import ThresholdHC.SharpConstants.SparseTransition
import ThresholdHC.SharpConstants.SparseClosure
import ThresholdHC.SharpConstants.SparseExpected
import ThresholdHC.SharpConstants.SparseGrowing
import ThresholdHC.SharpConstants.SparseWindow
import ThresholdHC.SharpConstants.FiveGame
import ThresholdHC.SharpConstants.SparseLong
import ThresholdHC.SharpConstants.SparsePotential
import ThresholdHC.SharpConstants.InspectionMinimax
import ThresholdHC.SharpConstants.SparseShort
import ThresholdHC.SharpConstants.AdaptUnknown
import ThresholdHC.SharpConstants.OneTapePrefixes
import ThresholdHC.SharpConstants.InspectionStream
import ThresholdHC.SharpConstants.ThirdTape
import ThresholdHC.SharpConstants.HeatProduct
import ThresholdHC.SharpConstants.FiveUniform
import ThresholdHC.SharpConstants.Adaptation
import ThresholdHC.SharpConstants.Truncated
import ThresholdHC.SharpConstants.UniversalRules
import ThresholdHC.SharpConstants.InspectionBound
import ThresholdHC.SharpConstants.InteriorLimits
import ThresholdHC.SharpConstants.UnbiasedMinimum
import ThresholdHC.SharpConstants.FiniteMinimax
import ThresholdHC.SharpConstants.CriticalPosterior
import ThresholdHC.SharpConstants.Unbiased
import ThresholdHC.SharpConstants.TwoGaps
import ThresholdHC.SharpConstants.Sparse
import ThresholdHC.SharpConstants.Attainment
import ThresholdHC.SharpConstants.FairWalk
import ThresholdHC.SharpConstants.HeatUpper
import ThresholdHC.SharpConstants.UniformLower
import ThresholdHC.SharpConstants.BudgetTrees

/-!
Selected exact types. The separate axiom audit and kernel replay cover
all declarations in the package, including supporting lemmas.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology
open ThresholdHC.SharpConstants
open ThresholdHC.Tier6 (Gap modulus)

example : ∃! y : ℝ, 0 < y ∧
    y * (Real.exp (-(y^2 / 2)) * ∫ t : ℝ in 0..y, Real.exp (t^2/2)) = 1 :=
  davisAlpha_existsUnique

example : 1.30692972771928 < davisAlpha ∧ davisAlpha < 1.30692972771929 :=
  davisAlpha_bounds

example : 0.43064489 < 1 - davisAlpha^2 / 3 ∧ 1 - davisAlpha^2 / 3 < 0.43064490 :=
  davis_work_saving_bounds

example {x : ℝ} (h : |x| ≤ 1) (h0 : x ≠ 0) :
    HasSum (heatPaid x) ((if 0 < x then 1 else -1)/2) :=
  heat_calibration h h0

example : ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, s ≤ n+1 → s % 2 = (n+1) % 2 →
    heatMass (n+1) s < heatArrival n s →
    |heatScore (n+1) s - davisBeta * √(n+1:ℝ)| ≤ C :=
  heatScore_davis_exit

example : Tendsto (fun n => heatFairAbs n / heatFairRoot n) atTop (𝓝 davisAlpha) :=
  heat_davis_ratio

example {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν]
    {C Z : A → ℝ} {N η : ℝ} {b : ℕ}
    (hC : ∀ a, 1 ≤ C a) (hN : ∀ a, C a ≤ N) (hb : 4*N ≤ b) (hη : η < 1/4)
    (hm : Measurable C) (hZ : Measurable Z) (hz : MemLp Z 2 ν) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
    let m := ∫ x, Z x ∂ν
    let v := variance Z ν
    let c := ∫ x, C x ∂ν
    let p := ν.real {x | η*b < C x}
    MemLp avg 2 P ∧ (∫ ω, avg ω ∂P) = m ∧
      b * variance avg P ≤ v*c/(1-2*η) +
        2*c*(∫ x, if η*b < C x then (Z x-m)^2 else 0 ∂ν) + 2*p*v*(b+N) :=
  completed_averages hC hN hb hη hm hZ hz

example :
    oneCoinDual ((2⁻¹ : ℝ≥0∞) • Measure.dirac (⟨3/10, by norm_num⟩ : Gap)
      + (2⁻¹ : ℝ≥0∞) • Measure.dirac (⟨1/2, by norm_num⟩ : Gap)) =
    ENNReal.ofReal ((√(756/7769) + 1/5)^2 / (4 * (756/7769))) :=
  TwoGaps.dual_exact

example :
    let C := (oneCoinDual TwoGaps.law).toReal
    let invMean := ∫ d, (d : ℝ)⁻¹ ∂TwoGaps.law
    0.67333365 < C ∧ C < 0.67333366 ∧ 1.5150007 < 16 * C / invMean^2 ∧ 16 * C / invMean^2 < 1.5150008 :=
  TwoGaps.numerical_bounds

example (m : ℕ) :
    Tendsto (fun e => Sparse.hardGain m e / e^2) (𝓝[>] (0:ℝ)) (𝓝 (Sparse.V m / 4)) :=
  Sparse.fixed_cap m

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) : oneCoinDual μ < ⊤ :=
  oneCoinDual_lt_top μ hI

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ENNReal.ofReal ((∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2 / 16) ≤ oneCoinDual μ ∧
    (oneCoinDual μ = ENNReal.ofReal ((∫ d : Gap, (d:ℝ)⁻¹ ∂μ)^2 / 16) ↔
      ∃ d : Gap, μ = Measure.dirac d) :=
  oneCoinDual_oracle μ hI

example : oneCoinDual μ ≤
    liminf (fun B => ENNReal.ofReal (B * (finiteTreeMinimax μ B)^2)) atTop :=
  oneCoinDual_le_liminf_finiteTreeMinimax μ

example {B : ℝ} (hB : 0 ≤ B) :
    prefixMinimax μ B = finiteTreeMinimax μ B :=
  prefixMinimax_eq_finiteTreeMinimax μ hB

example (hu : ∀ x : ℝ, 0 < x → x ≤ 1 / 2 → gapCDF μ x = 2*x)
    (n k : ℕ) (hk : k ≤ n) (hl : n-k ≤ k) :
    fullPosterior μ n k = (n+1 : ℝ)*heatQ n (k-(n-k)) :=
  uniform_posterior_identity μ hu n k hk hl

example :
    let ν := (2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume
    ENNReal.ofReal (davisAlpha/4) ≤ liminf (fun B =>
        ENNReal.ofReal (finiteTreeMinimax ν B / ((2 + Real.log (B/4)) / √B))) atTop :=
  uniform_tree_minimax_explicit

section Heat

variable (hi : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hp : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hd : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hi hp hd

example :
    Tendsto (fun n : ℕ => ((∫ d : Gap, heatCappedWork (2*d.val) n ∂μ) *
      (∫ d : Gap, heatCappedSecond (2*d.val) n ∂μ)) / (cappedMoment μ (√n))^2)
      atTop (𝓝 ((davisAlpha/4)^2)) :=
  heat_integrated_product μ hi hp hd

example {L : ℝ} (hL : (davisAlpha/4)^2 < L) :
    ∀ᶠ B : ℝ in atTop, ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      heatRiskSq μ q B ≤ L * modulus μ (1/√B)^2 :=
  heat_risk_upper μ hi hp hd hL

end Heat

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    let C := (oneCoinDual μ).toReal
    let invMean := ∫ d : Gap, (d:ℝ)⁻¹ ∂μ
    oneCoinDual μ < ⊤ ∧ 0 < C ∧ invMean^2 / 16 ≤ C ∧
    (C = invMean^2 / 16 ↔ ∃ d, μ = Measure.dirac d) ∧
    Tendsto (fun B => B * (finiteTreeMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (prefixMinimax μ B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (hardTreeMinimax μ B)^2) atTop (𝓝 C) :=
  finite_inverse_minimax μ hI

example :
    let C := (√(756/7769) + 1/5)^2 / (4 * (756/7769))
    Tendsto (fun B => B * (prefixMinimax TwoGaps.law B)^2) atTop (𝓝 C) ∧
    Tendsto (fun B => B * (hardTreeMinimax TwoGaps.law B)^2) atTop (𝓝 C) :=
  TwoGaps.minimax_exact

example {Ω : Type*} [MeasurableSpace Ω] {ν : (Gap → ℝ) → Measure Ω}
    {T : Ω → ℕ} {X : Ω → ℝ} (hp : HasAdaptivePrefixes μ ν T X)
    (hT : Measurable T) (hX : Measurable X) {W V : ℝ} (hW : 0 ≤ W) (hV : 0 ≤ V)
    (h : ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Set.Icc (0:ℝ) 1) →
      IsProbabilityMeasure (ν f) ∧ (∫ ω, X ω ∂ν f) = ThresholdHC.Tier6.signMean μ f ∧
      (∫⁻ ω, ENNReal.ofReal (T ω:ℝ) ∂ν f) ≤ ENNReal.ofReal W ∧
      (∫⁻ ω, ENNReal.ofReal ((X ω-ThresholdHC.Tier6.signMean μ f)^2) ∂ν f) ≤ ENNReal.ofReal V) :
    oneCoinDual μ ≤ ENNReal.ofReal (V*W) :=
  hp.unbiased_product μ hT hX hW hV h

example {B R : ℝ} (hB : 4 ≤ B) (hR : 0 ≤ R)
    (h : ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      heatRiskSq μ q B ≤ R) : R ∈ hardTreeRiskSet μ B :=
  heat_hard_tree_risk μ hB hR h

example (hi : ¬Integrable (fun d : Gap => 1 / d.val) μ)
    (hp : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
    (hr : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun B => finiteTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => prefixMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst μ B / modulus μ (1/√B)) atTop (𝓝 (davisAlpha/4)) :=
  critical_limits μ hi hp hr

example {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => gapCDF μ x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun B => √B * prefixMinimax μ B / Real.log B) atTop (𝓝 (c*davisAlpha/8)) ∧
    Tendsto (fun B => √B * hardTreeMinimax μ B / Real.log B) atTop (𝓝 (c*davisAlpha/8)) ∧
    Tendsto (fun B => √B * heatWorst μ B / Real.log B) atTop (𝓝 (c*davisAlpha/8)) :=
  linear_gap_limits μ hc h

example :
    let ν := (2 : ℝ≥0∞) • Measure.comap (Subtype.val : Gap → ℝ) volume
    let ω := fun B : ℝ => (2 + Real.log (B/4)) / √B
    Tendsto (fun B => prefixMinimax ν B / ω B) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => hardTreeMinimax ν B / ω B) atTop (𝓝 (davisAlpha/4)) ∧
    Tendsto (fun B => heatWorst ν B / ω B) atTop (𝓝 (davisAlpha/4)) :=
  uniform_critical_explicit

section MoreResults
open ThresholdHC.Tier6 (signMean)

example : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
    |heatWork x - davisAlpha/(davisBeta*x)| ≤ K * Real.log (2/x) ∧
    |heatSecond x - davisAlpha*davisBeta/(4*x)| ≤ K * Real.log (2/x) :=
  heat_moments

example {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    Truncated.invMean δ = 2*Real.log (1/δ)/(1-δ) :=
  Truncated.invMean_eq hd hu

example :
    Tendsto (fun δ => (oneCoinDual (Truncated.law δ)).toReal / (Truncated.invMean δ)^2)
      (𝓝[>] 0) (𝓝 (davisAlpha^2/16)) :=
  Truncated.dual_limit

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) (r : ℝ → ℝ)
    (hr : ∀ᶠ B in atTop, RevealedRisk μ B (r B)) :
    ENNReal.ofReal (inspectMoment μ^2/16) ≤ liminf (fun B => ENNReal.ofReal (B*r B)) atTop :=
  inspection_lower μ hI r hr

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) (b : ℕ) (hb : 0 < b) :
    IsGreatest {r : ℝ | ∃ q : Gap → ℝ, Measurable q ∧ (∀ d, q d ∈ Set.Icc (0:ℝ) 1) ∧
        r = ∫ ω, (inspectEstimate μ b ω - signMean μ q)^2
          ∂Measure.infinitePi (fun _ : ℕ => binaryTapeLaw (inspectGapLaw μ) q)}
      (inspectMoment μ^2 / (16*b)) :=
  inspect_worst μ hI b hb

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    HasSum (fun k => ∑' j, inspectMass μ k j Set.univ) 1 :=
  inspect_terminates μ hI

example (B : ℝ) (hB : 4 ≤ B) :
    let b := ⌊B⌋₊
    ∃ (m : ℕ) (p Y : Fin m → ℝ) (N K : Fin m → Fin b → ℕ),
      SamplingTree p N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (μ : Measure Gap) [IsProbabilityMeasure μ] (q : Gap → ℝ), Measurable q →
        (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        (∑ w, (p w * ∏ i, wordLaw μ q (N w i) (K w i)) * (Y w-signMean μ q)^2) =
          heatRiskSq μ q B :=
  heat_sampling_tree B hB

example (B : ℝ) (hB : 51 ≤ B) :
    let b := ⌊B⌋₊
    ∃ (m : ℕ) (p Y : Fin m → ℝ) (N K : Fin m → Fin b → ℕ),
      SamplingTree p N K (fun _ => b) 1 0 0 univ ∧
      (∀ w, (∑ i, N w i) = b) ∧
      ∀ (μ : Measure Gap) [IsProbabilityMeasure μ] (q : Gap → ℝ), Measurable q →
        (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        (∑ w, (p w * ∏ i, wordLaw μ q (N w i) (K w i)) * (Y w-signMean μ q)^2) =
          balanceRiskSq μ q B :=
  balance_sampling_tree B hB

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (A B Z : ℕ × ℕ → ℝ) (W V : ℝ),
      (∀ i, 0 ≤ A i ∧ 0 ≤ B i) ∧ A (0,0) = 0 ∧ HasSum A 1 ∧
      (∀ j, A j + B j = (if j = (0,0) then 1 else 0) +
        ∑ i ∈ parentStates j, predictive μ i j * B i) ∧
      (∀ i, A i / (A i + B i) ∈ Set.Icc (0:ℝ) 1 ∧
        (A i + B i) * (A i / (A i + B i)) = A i ∧
        (A i + B i) * (1 - A i / (A i + B i)) = B i) ∧
      W * V = (oneCoinDual μ).toReal ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let ν := countCallLaw μ A q
        IsProbabilityMeasure ν ∧
        (∀ i, 0 ≤ orientedMass μ q A i ∧ 0 ≤ orientedMass μ (fun d => 1-q d) A i ∧
          orientedMass μ q A i + orientedMass μ (fun d => 1-q d) A i = A i) ∧
        Integrable (fun x => (countDuration x:ℝ)) ν ∧ MemLp (countScore Z) 2 ν ∧
        (∫ x, (countDuration x:ℝ) ∂ν) = W ∧ (∫ x, countScore Z x ^ 2 ∂ν) = V ∧
        (∫ x, countScore Z x ∂ν) + 1/2 = signMean μ q ∧
        ν.map (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) =
        (branchLaw A true).map (fun x => ((countDuration x:ℝ), countScore Z x ^ 2)) :=
  optimal_count_law μ hI

variable (hinv : ¬Integrable (fun d : Gap => 1 / d.val) μ)
  (hpos : ∀ x : ℝ, 0 < x → 0 < gapCDF μ x)
  (hdyad : Tendsto (fun x => gapCDF μ (2 * x) / gapCDF μ x) (𝓝[>] 0) (𝓝 2))

include hinv hpos

example (hreg : ∀ a : ℝ, 0 < a →
      Tendsto (fun x => gapCDF μ (a*x) / gapCDF μ x) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun B => heatWorst μ (davisAlpha^2/3 * B) / balanceWorst μ B) atTop (𝓝 1) :=
  heat_balance_equal_error μ hinv hpos hreg

include hdyad

example : Tendsto (fun B => balanceWorst μ B / modulus μ (1/√B)) atTop (𝓝 (√3/4)) :=
  balance_limit μ hinv hpos hdyad

variable (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
  (hθ : signMean μ q ∈ Set.Ioo (0:ℝ) 1)
include hm hq hθ

example :
    let b := fun B : ℝ => ⌊B⌋₊
    let N := fun B => b B / 4
    let P := fun B => heatCallLaw μ q (N B)
    let _ : ∀ B, IsProbabilityMeasure (P B) := fun B => heatCallLaw_probability μ q hm hq (N B)
    let K := fun B => completedCount (heatCallCost (N B)) (b B)
    let avg := fun B ω => (∑ j ∈ range (K B ω), heatCallScore (ω j)) / (K B ω : ℝ)
    TendstoInDistribution (fun B ω => (max 0 (min 1 (avg B ω + 1/2)) - signMean μ q) /
      modulus μ (1/√B)) atTop id (fun B => Measure.infinitePi (fun _ : ℕ => P B))
        (gaussianReal 0 ((davisAlpha/4)^2).toNNReal) :=
  heat_clt μ hinv hpos hdyad q hm hq hθ

example :
    Tendsto (fun B => heatRiskSq μ q B / modulus μ (1/√B)^2) atTop
      (𝓝 ((davisAlpha/4)^2)) :=
  heat_clt_moment μ hinv hpos hdyad q hm hq hθ

example :
    let b := fun B : ℝ => ⌊B⌋₊
    let N := fun B => (b B + 10) / 15
    let P := fun B => balCallLaw μ q (N B)
    let K := fun B => completedCount (heatCallCost (N B)) (b B)
    let avg := fun B ω => (∑ j ∈ Finset.range (K B ω), heatCallScore (ω j)) / (K B ω : ℝ)
    letI : ∀ B, IsProbabilityMeasure (P B) := fun _ => balCallLaw_probability μ q hm hq _
    TendstoInDistribution
      (fun B ω => (max 0 (min 1 (avg B ω + 1/2)) - signMean μ q) / modulus μ (1/√B))
      atTop id (fun B => Measure.infinitePi (fun _ : ℕ => P B))
      (gaussianReal 0 ((3:ℝ)/16).toNNReal) :=
  balance_clt μ hinv hpos hdyad q hm hq hθ

example :
    Tendsto (fun B => balanceRiskSq μ q B / modulus μ (1/√B)^2) atTop (𝓝 (3/16)) :=
  balance_clt_moment μ hinv hpos hdyad q hm hq hθ

end MoreResults

section Attainment
open ThresholdHC.Tier6 (signMean)

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    IsLeast (unbiasedProducts μ) (oneCoinDual μ).toReal :=
  unbiased_minimum μ hI

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∃ (σ : Measure InfiniteFlowSeed) (Y : InfiniteFlowSeed × (ℕ → Bool) → ℕ × ℝ)
      (W V : ℝ), IsProbabilityMeasure σ ∧ Measurable Y ∧
      (∀ s x y, 0 < (Y (s,x)).1 → (∀ j < (Y (s,x)).1, x j = y j) → Y (s,y) = Y (s,x)) ∧
      V*W = (oneCoinDual μ).toReal ∧
      ∀ q : Gap → ℝ, Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
        let P := σ.prod (binaryTapeLaw μ q)
        (∀ᵐ a ∂P, 0 < (Y a).1) ∧ Integrable (fun x => ((Y x).1:ℝ)) P ∧
        MemLp (fun x => (Y x).2) 2 P ∧ (∫ x, ((Y x).1:ℝ) ∂P) = W ∧
        (∫ x, (Y x).2 ∂P) + 1/2 = signMean μ q ∧
        variance (fun x => (Y x).2) P = V - (signMean μ q - 1/2)^2 :=
  one_coin_tape μ hI

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    ∀ᵐ ω ∂inspectSource μ, ∃ j, inspectHit ω j :=
  inspect_ae_hit μ hI

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    (inspectSource μ).map inspectSelected = inspectGapLaw μ :=
  inspectSelected_law μ hI

end Attainment

section Companion

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) {q r : Gap → ℝ}
    (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    (hr : Measurable r) (hr' : ∀ d, r d ∈ Set.Icc (0:ℝ) 1) :
    variance (fun a => 1/2+a.2) (thirdLaw μ q) * (∫ a, a.1 ∂thirdLaw μ r) ≤
      3/20 * (inspectMoment μ)^2 :=
  third_score_product μ hm hq hI hr hr'

example {ι : Type*} {l : Filter ι} {d : ι → Gap}
    (hd : Tendsto (fun i => (d i:ℝ)) l (𝓝 0)) :
    Tendsto (fun i => (d i:ℝ) * thirdFairVariance (d i)) l (𝓝 (3/20)) :=
  third_score_sharp hd

example :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      M ≤ (∫ d : Gap, d.val⁻¹ ∂μ) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 ∧
      oneCoinDual μ ≤ ENNReal.ofReal ((∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8) :=
  heatSharp_large_inverse

example :
    ∃ N : ℕ, ∀ μ : Measure Gap, IsProbabilityMeasure μ →
      Integrable (fun d : Gap => d.val⁻¹) μ →
      (∀ᵐ d ∂μ, ∑ n ∈ Finset.range N, heatSharpResidual (2*d.val) n ≤ 0) →
      (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
        (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 :=
  heatSharp_finite_reduction

open ThresholdHC.SharpConstants.Five

example :
    ∃ e : ℝ, 0 < e ∧ ∀ (μ : Measure Gap) [IsProbabilityMeasure μ]
      (q : Gap → ℝ), Measurable q → (∀ d, q d ∈ Set.Icc (0:ℝ) 1) →
      ∀ B : ℝ, 5 ≤ B → B < 6 →
      let ω := modulus μ (1/Real.sqrt B)
      treeRisk μ q (known (mass μ slope)) ≤ (knownHi^2-e)*ω^2 ∧
      treeRisk μ q common ≤ (commonHi^2-e)*ω^2 :=
  strict_upper

example {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ (a : Ω → Sparse.Policy 5 5) (z : Ω → Sparse.Pay 5),
      let L := fun t ω => loss t δ 5 (a ω) (z ω) []
      Integrable (L witness) ν → Integrable (L 0) ν → Integrable (L mixPoint) ν →
      knownLo^2 * weight witness ^ 2 < ∫ ω, L witness ω ∂ν ∧
      ∃ t ∈ ({0,mixPoint} : Set ℝ), commonLo^2 * weight t ^ 2 < ∫ ω, L t ω ∂ν :=
  randomized_lower ν

end Companion

example {R : ℕ → ℝ → ℝ → ℝ} (h : AdaptStoppedRisk R) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo (0:ℝ) 1 →
      1 < ⨆ t ∈ Set.Ioo (-1:ℝ) 1, limsup (fun n : ℕ => ENNReal.ofReal (4*x^2*n*R n x t)) atTop :=
  adapt_pointwise_limsup h.approx

example {R : ℕ → ℝ → ℝ → ℝ} (h : AdaptStoppedRisk R) :
    ∀ᵐ x : ℝ, |x-4/5| < 1/100000 → ∀ᵐ t : ℝ, |t-17/100| < 1/100000 →
      ENNReal.ofReal (25/24) ≤ limsup (fun n : ℕ => ENNReal.ofReal (4*x^2*n*R n x t)) atTop :=
  adapt_pointwise_limsup_quantitative h.approx

example {ι : Type*} {l : Filter ι} (m : ι → ℕ) (e : ι → ℝ)
    (hm : ∀ᶠ i in l, 1 ≤ m i) (he : ∀ᶠ i in l, 0 < e i)
    (hd : Tendsto (fun i => e i * 2^m i) l (𝓝 0)) :
    Tendsto (fun i => Sparse.hardGain (m i) (e i) / ((e i)^2*Sparse.V (m i)/4)) l (𝓝 1) :=
  Sparse.growing_short_cap m e hm he hd

example (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) :
    Tendsto (fun B => B * (revealedMinimax μ B)^2) atTop (𝓝 (inspectMoment μ^2/16)) :=
  revealed_minimax μ hI

open ThresholdHC.SharpConstants.Five.Fixed in
example {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    knownSq B + 71/10^7 ≤ commonSq B ∧ 7/10^6 < commonSq B - knownSq B :=
  separation hB hB'

example {ι : Type*} {l : Filter ι} (m : ι → ℕ) (e : ι → ℝ)
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (hm : Tendsto (fun i => e i * 2^m i) l atTop)
    (hs : Tendsto (fun i => (m i:ℝ)*(e i)^3) l (𝓝 0)) :
    Tendsto (fun i => Sparse.hardGain (m i) (e i) / e i) l (𝓝 2) :=
  Sparse.growing_long_cap m e he₀ he hm hs

open ThresholdHC.SharpConstants.Five.Fixed in
example :
    0.50051400053413317 < K ∧ K < 0.50051400053413318 ∧
    0.50054771533217610 < U ∧ U < 0.50054771533217611 :=
  decimal_bounds

example {ι : Type*} {l : Filter ι} {B e : ι → ℝ}
    (hB : Tendsto B l atTop) (he : Tendsto e l (𝓝[>] 0))
    (hsmall : Tendsto (fun i => B i * (e i)^3) l (𝓝 0)) :
    Tendsto (fun i => Sparse.expectedGain (B i) (e i) / e i) l (𝓝 2) :=
  Sparse.expected_growing hB he hsmall

example {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun e => Sparse.expectedGain B e / e) (𝓝[>] (0:ℝ))
      (𝓝 (if B ≤ 3 then B/3 else 2-3/B)) :=
  Sparse.expected_fixed hB

example {ι : Type*} {l : Filter ι} {m : ι → ℕ} {e : ι → ℝ} {M : ℝ}
    (hm : Tendsto m l atTop) (he : Tendsto e l (𝓝[>] 0)) (hM : ∀ᶠ i in l, e i * 2^m i ≤ M) :
    Tendsto (fun i => Sparse.hardGain (m i) (e i) / e i -
      Sparse.criticalG (Sparse.J (e i * 2^m i))) l (𝓝 0) :=
  Sparse.critical_window hm he hM

example :
    Tendsto (fun m : ℕ => Sparse.hardGain m ((1/2:ℝ)^m) / ((1/2:ℝ)^m)) atTop (𝓝 (Sparse.J 1)) ∧
      0.425012030511 < Sparse.J 1 ∧ Sparse.J 1 < 0.425012030512 :=
  Sparse.critical_dyadic

example (n : ℕ) (hn : 400 ≤ n) : heatSharpExit n :=
  heatSharp_exit_from_400 n hn

example {x : ℝ} (h₀ : 0 < x) (hx : x ≤ 1) :
    x*(heatSecond x + (72/625)*heatWork x) ≤ 12/25 :=
  heatSharp_pointwise h₀ hx

example (μ : Measure Gap) [IsProbabilityMeasure μ] (hi : Integrable (fun d : Gap => d.val⁻¹) μ) :
    (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
      (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 :=
  heat_product_universal μ hi

section FiveFlipOptima
open ThresholdHC.SharpConstants.Five
open ThresholdHC.SharpConstants.Five.Fixed

example :
    (∃ t : ℝ, KnownRoot t ∧ K^2 = P t (bestPay t)/(1-slope*t)^2) ∧
    (∃ t b : ℝ, CommonRoot t b ∧ U^2 = P 0 (mixturePay t b)) :=
  exact_window

example :
    (∀ B ∈ Set.Ico (5:ℝ) 6, ∀ (μ : Measure Gap) [IsProbabilityMeasure μ],
       (deterministic (optimalKnownPay (mass μ slope))).covers μ B (K^2)) ∧
    ∃ t b : ℝ, CommonRoot t b ∧ ∀ B ∈ Set.Ico (5:ℝ) 6, ∀ (μ : Measure Gap) [IsProbabilityMeasure μ],
       (deterministic (mixturePay t b)).covers μ B (U^2) :=
  exact_policies

example (v z : Pay) : (plan v).1 = (plan z).1 := same_tree v z

example {t y : ℝ} (h : KnownRoot t) (hy : y ∈ Set.Icc (0:ℝ) (1/32))
    (he : localSlope y = 0) : y = t :=
  h.unique hy he

example {t y : ℝ} (h : KnownRoot t) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (he : P y (optimalKnownPay y) = K^2*(1-slope*y)^2) : y = t :=
  h.unique_max hy he

example {t b r c : ℝ} (h : CommonRoot t b) (g : CommonRoot r c) : t = r ∧ b = c :=
  h.unique g

end FiveFlipOptima

section ObservedTapes
local instance : MeasurableSpace (Option Bool) := ⊤
open ThresholdHC.SharpConstants.Bridge

example {n : ℕ} (μ : Measure Gap) [IsProbabilityMeasure μ]
    {f : Gap → ℝ} (hf : Measurable f) (p : Bridge.Policy) (w : Fin n → Bool) :
    (∫ g, hiddenLikelihood f p w g ∂Measure.infinitePi (fun _ : ℕ => μ)) =
      pathLikelihood μ f p w :=
  integral_hiddenLikelihood μ hf p w

variable {R Ω : Type} [MeasurableSpace R] [MeasurableSpace Ω]
    {μ : Measure Gap} [IsProbabilityMeasure μ] {P : Measure R} [IsProbabilityMeasure P]
    {ν : (Gap → ℝ) → Measure Ω} {p : R → Bridge.Policy} {seed : Ω → R} {tape : Ω → Bridge.Tape}

example (h : Bridge.Realizes μ P ν p seed tape) (out : R × Bridge.Tape → ℝ)
    (ho : Measurable out) (hfin : ∀ f, Bridge.Valid f → ∀ᵐ z ∂ν f, Bridge.total (tape z) ≠ ∞) :
    HasAdaptivePrefixes μ ν (fun z => Bridge.duration (tape z)) (fun z => out (seed z,tape z)) :=
  h.hasAdaptivePrefixes out ho hfin

example (h : Bridge.Realizes μ P ν p seed tape) (out : R × Bridge.Tape → ℝ)
    (ho : Measurable out) {B : ℝ}
    (hw : ∀ f, Bridge.Valid f → (∫⁻ z, Bridge.total (tape z) ∂ν f) ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (prefixMinimax μ B) ≤ Bridge.worstRMS μ ν (fun z => out (seed z,tape z)) :=
  h.prefixMinimax_le out ho hw

end ObservedTapes
