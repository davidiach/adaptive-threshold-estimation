import ThresholdHC.Tilt.Final
import ThresholdHC.Tilt.Renewal

/-! Restatements at the interface between the lottery, age and renewal arguments. -/
set_option autoImplicit false
open MeasureTheory Finset ThresholdHC.Tilt

example {N j : ℝ} (hj : 1 ≤ j) (hN : j ≤ N) (s : ℝ) :
    stop N j s ∈ Set.Ico (0:ℝ) 1 ∧ stop N j s ≤ s^2/(j^2+s^2) :=
  ⟨stop_mem hj hN s, stop_le_original hj hN s⟩

example (N p : ℝ) (n k : ℕ) (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    alive N p n k = mass p n k * H N n (balance n k) :=
  alive_eq N p n k hn hk

example (N p : ℝ) (n k : ℕ) (hpos : 0 < n) (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    stopped N p n k = mass p n k * (balance n k ^ 2 / (n:ℝ)^2) * B N n (balance n k) :=
  stopped_eq N p n k hpos hn hk

example (N p : ℝ) (n : ℕ) :
    (∑ j ∈ range (n+1), ∑ k ∈ range (j+1), stopped N p j k) + survival N p n = 1 :=
  law_total N p n

example {N p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {n k : ℕ}
    (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    0 ≤ alive N p n k ∧ 0 ≤ stopped N p n k :=
  law_nonneg hp hn hk

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hmeas : Measurable p) (hp : ∀ a, p a ∈ Set.Icc (0:ℝ) 1)
    {N : ℕ} (hN : 0 < N) :
    (∑ j ∈ range N, (j:ℝ)*mixedSurvival μ p N j) /
      (∑ j ∈ range N, mixedSurvival μ p N j) ≤ 0.363*N :=
  tilted_age μ p hmeas hp hN

example {w u w' u' : ℕ → ℝ} {N : ℕ}
    (h : Renewal w u) (h' : Renewal w' u')
    (hN : 0 < N) (hm : ∑ j ∈ range N, w' (j+1) = 1)
    (hd : ∀ j, 0 < j → j < N → (1-(j:ℝ)/(2*N)) * w j ≤ w' j)
    {c c' : ℝ} (hc : 0 < c) (hcc : c ≤ c')
    (hb : ∀ n, n < N → 0.63/c ≤ u n) (n : ℕ) :
    0.315/c' ≤ u' n :=
  renewal_minorization h h' hN hm hd hc hcc hb n

example {N k : ℝ} (hN : 79 ≤ N) (hk : 26-13/79 ≤ k) :
    1 + (0.363 + 0.685^12 + 1/N)/(k-2) ≤ 1.0163 ∧
    1/(k-3) ≤ 0.044 ∧ 24*N ≤ k*N-1-N :=
  renewal_constants hN hk
