import ThresholdHC.Quintic.Projection
import ThresholdHC.Quintic.Endpoint
import ThresholdHC.Quintic.Risk
import ThresholdHC.Quintic.Variance

/-! Restatements of the main formal results. -/
set_option autoImplicit false
open MeasureTheory ThresholdHC.Quintic

example {k η f y p : ℝ} (hk : 0 < k) (hd : 0 < 1 - k * η^2)
    (hf : 0 ≤ f) (hp : f - η*y ≤ p) :
    f^2 - y^2/k ≤ p^2/(1-k*η^2) :=
  projection hk hd hf hp

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {k η : ℝ} (hk : 0 < k) (hd : 0 < 1-k*η^2)
    (f a b w : Ω → ℝ) (ifn : Integrable f μ) (ia : Integrable a μ)
    (ib : Integrable b μ) (iw : Integrable w μ) (hw : ∀ i, 0 ≤ w i)
    (test : ∀ i, (max 0 (|f i|-η*(a i-b i)))^2/(1-k*η^2)
                 + (a i+b i)^2/k ≤ w i^2) :
    (∫ i, |f i| ∂μ)^2 + 4*(∫ i, a i ∂μ)*(∫ i, b i ∂μ)/k
      ≤ (∫ i, w i ∂μ)^2 :=
  integral_mixture hk hd f a b w ifn ia ib iw hw test

example {s t k k₁ k₂ K η f f₁ f₂ a b b₁ b₂ u ρ : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t = 1) (hη : 0 ≤ η) (hK : 0 < K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hd₁ : 0 < 1-k₁*η^2) (hd₂ : 0 < 1-k₂*η^2)
    (ek : k = s*k₁+t*k₂) (ef : f = s*f₁+t*f₂) (eb : b ≤ s*b₁+t*b₂)
    (small₁ : projected k₁ η f₁ a b₁ ≤ ρ^2)
    (small₂ : projected k₂ η f₂ a b₂ ≤ ρ^2)
    (large₁ : u^2*projected k₁ η f₁ a b₁ ≤ ρ^2*((2*K-k₁)/K^2))
    (large₂ : u^2*projected k₂ η f₂ a b₂ ≤ ρ^2*((2*K-k₂)/K^2)) :
    projected k η f a b ≤ ρ^2 ∧ u^2*projected k η f a b ≤ ρ^2/k :=
  interpolate hs ht hst hη hK ha hb hk₁ hk₂ hd₁ hd₂ ek ef eb small₁ small₂ large₁ large₂

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (σ f : Ω → ℝ) (ms : Measurable σ) (hs : ∀ i, |σ i| ≤ 1)
    (ifn : Integrable f μ) : |∫ i, σ i*f i ∂μ| ≤ ∫ i, |f i| ∂μ :=
  signed_bias σ f ms hs ifn

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N P β : ℝ} (hN : 0 < N) (hP : 0 < P) (hβ : 0 < β)
    (c v : Ω → ℝ) :
    (∫ i, c i ∂μ)/P * (∫ i, v i ∂μ) =
      4*(∫ i, scaledCost N β (c i) ∂μ)*(∫ i, scaledMoment N β (v i) ∂μ)/(P/N) :=
  variance_scale hN hP hβ c v

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N P B β η ρ bias variance mse : ℝ}
    (hN : 0 < N) (hB : 0 < B) (hP : B ≤ P) (hβ : 0 < β) (hρ : 0 ≤ ρ)
    (hη : 0 < 1-(P/N)*η^2)
    (d f c v : Ω → ℝ) (hd : Measurable d) (hdpos : ∀ i, 0 < d i)
    (ifn : Integrable f μ) (ic : Integrable c μ) (iv : Integrable v μ)
    (hbias : |bias| ≤ ∫ i, |f i| ∂μ)
    (hvar : variance ≤ (∫ i, c i ∂μ)/P * (∫ i, v i ∂μ))
    (hmse : mse ≤ bias^2 + variance)
    (tests : ∀ i,
      let V := projected (P/N) η (f i)
        (scaledCost N β (c i)) (scaledMoment N β (v i))
      V ≤ ρ^2 ∧ (d i*√N)^2*V ≤ ρ^2/(P/N)) :
    √mse ≤ ρ * ∫ i, min 1 (1/(d i*√B)) ∂μ :=
  risk hN hB hP hβ hρ hη d f c v hd hdpos ifn ic iv hbias hvar hmse tests

example {ι J : Type*} [Fintype ι] [Fintype J] {k scale variance : ℝ} (hk : 25-25/164 ≤ k)
    (hs : 0 ≤ scale) (p z t : ι → ℝ) (q g : ι → J → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1) (hc : ∑ i, p i*t i ≤ 0.16)
    (hq : ∀ i j, 0 ≤ q i j) (hq' : ∀ i, ∑ j, q i j = 1)
    (hg : ∀ i j, 0 ≤ g i j) (hg' : ∀ i j, g i j ≤ 1)
    (hmean : ∀ i, ∑ j, q i j*g i j ≤ 0.363+0.685^11+1/82)
    (hrec : variance ≤ scale*(∑ i, p i*(z i-∑ j, p j*z j)^2*
      (∑ j, q i j*(k/(k-t i-g i j))))) :
    variance ≤ scale*(∑ i, p i*(z i^2*(1.0172+0.043*t i))) :=
  variance_bound hk hs p z t q g hp hp' ht ht' hc hq hq' hg hg' hmean hrec
