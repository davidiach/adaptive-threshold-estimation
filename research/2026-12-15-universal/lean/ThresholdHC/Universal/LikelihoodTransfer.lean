import ThresholdHC.Universal.Likelihood
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Monoid

/-!
# Passing from a fair reference to two strictly positive gaps

In a finite terminal row, label j has N j flips including K j heads.
A fresh label has drift η or r, with probabilities 1-δ and δ. The two
experiments have all signs positive and all signs negative, respectively.
The change of probability relative to the fair experiment is a product
over labels. All terminal output values are allowed.
-/
noncomputable section
namespace ThresholdHC.Universal.Likelihood
open Finset Filter
open scoped Topology

/-- Ratio to the fair-tape probability, including repeated uses of a label. -/
def density (m : ℕ) (N K : ℕ → ℕ) (δ r η : ℝ) : ℝ :=
  ∏ j ∈ range m, ((1-δ)*word η (N j) (K j) + δ*word r (N j) (K j))

theorem density_zero (m : ℕ) (N K : ℕ → ℕ) (r : ℝ) :
    density m N K (1/10) r 0 = ∏ j ∈ range m, mix (word r (N j) (K j)) := by
  refine prod_congr rfl fun j _ => ?_
  simp only [word, add_zero, sub_zero, one_pow, mix]
  ring

/-- The gap is half the absolute drift. Here η and r are the positive drifts. -/
def modulus (B δ r η : ℝ) : ℝ :=
  (1-δ) * min 1 (1 / (η/2 * Real.sqrt B)) + δ * min 1 (1 / (r/2 * Real.sqrt B))

variable {ι : Type*}

/-- Mean squared loss for a terminal table with fair weights w and estimate Y. -/
def risk (m : ℕ) (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y : ι → ℝ)
    (δ r η u : ℝ) : ℝ :=
  ∑ i ∈ s, w i * density m (N i) (K i) δ r η * (Y i-u)^2

private theorem risk_cont (m : ℕ) (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ)
    (Y : ι → ℝ) (δ r u : ℝ) : Continuous fun η => risk m s w N K Y δ r η u := by
  unfold risk
  refine continuous_finsetSum s fun i _ =>
    (continuous_const.mul ?_).mul continuous_const
  unfold density
  refine continuous_finsetProd _ fun j _ =>
    (continuous_const.mul ?_).add continuous_const
  exact ((continuous_const.add continuous_id).pow _).mul
    ((continuous_const.sub continuous_id).pow _)

private theorem modulus_alt {m : ℕ} {B r : ℝ} (hB : (m:ℝ) ≤ B) (hr : 0 < r)
    (hrm : (m:ℝ)*r^2 =16) (η : ℝ) : modulus B (1/10) r η ≤ 19/20 := by
  have hb : 0 ≤ B := (Nat.cast_nonneg _).trans hB
  have h : 4 ≤ r * Real.sqrt B := by
    have hh := mul_le_mul_of_nonneg_right hB (sq_nonneg r)
    have h' : (4:ℝ)^2 ≤ (r * Real.sqrt B)^2 := by
      rw [mul_pow, Real.sq_sqrt hb]
      linarith
    nlinarith [show 0 ≤ r * Real.sqrt B by positivity]
  have h' : 1 / (r/2 * Real.sqrt B) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith : 0 < r/2 * Real.sqrt B)]
    linarith
  unfold modulus
  linarith only [min_le_left (1:ℝ) (1 / (η/2 * Real.sqrt B)), (min_le_right (1:ℝ) _).trans h']

private theorem modulus_base (B r η : ℝ) : modulus B 0 r η ≤ 1 := by
  simp [modulus]

private theorem rms_of_strict {u y : ℝ} (h : u^2 < y) : u < Real.sqrt y := by
  have hh := Real.sqrt_nonneg y
  have hs := Real.sq_sqrt ((sq_nonneg u).trans h.le)
  nlinarith

/-- One of the four limiting experiments has strictly excessive risk.
The comparison constants 1 and 19/20 are upper bounds for the moduli. -/
theorem one_of_four {m : ℕ} {r c : ℝ}
    (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y : ι → ℝ)
    (h : (3+(19/20)^2)*c^2 <
      ∑ i ∈ s, w i * ((3+density m (N i) (K i) (1/10) r 0)*(Y i-1)^2 +
                       (3+density m (N i) (K i) (1/10) (-r) 0)*(Y i)^2)/2) :
    c^2 < risk m s w N K Y 0 r 0 1 ∨ c^2 < risk m s w N K Y 0 (-r) 0 0 ∨
    (c*(19/20))^2 < risk m s w N K Y (1/10) r 0 1 ∨
    (c*(19/20))^2 < risk m s w N K Y (1/10) (-r) 0 0 := by
  have he :
      ∑ i ∈ s, w i * ((3+density m (N i) (K i) (1/10) r 0)*(Y i-1)^2 +
                       (3+density m (N i) (K i) (1/10) (-r) 0)*(Y i)^2)/2 =
      (3*risk m s w N K Y 0 r 0 1 + 3*risk m s w N K Y 0 (-r) 0 0 +
      risk m s w N K Y (1/10) r 0 1 + risk m s w N K Y (1/10) (-r) 0 0)/2 := by
    unfold risk
    simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hb (a : ℝ) : density m (N i) (K i) 0 a 0 = 1 := by simp [density, word]
    rw [hb, hb]
    ring
  rw [he] at h
  by_contra! h'
  obtain ⟨hp,hq,hu,hv⟩ := h'
  linarith only [h,hp,hq,hu,hv]

/-- Every sufficiently small positive drift yields a counterexample to
the proposed bound c for one of the four positive-gap experiments. -/
theorem transfer {m : ℕ} {B r c : ℝ} (hB : (m:ℝ) ≤ B) (hr : 0 < r)
    (hrm : (m:ℝ)*r^2 =16) (hc : 0 ≤ c)
    (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y : ι → ℝ)
    (h : (3+(19/20)^2)*c^2 <
      ∑ i ∈ s, w i * ((3+density m (N i) (K i) (1/10) r 0)*(Y i-1)^2 +
                       (3+density m (N i) (K i) (1/10) (-r) 0)*(Y i)^2)/2) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η < r ∧ ∃ δ : ℝ, (δ = 0 ∨ δ = 1/10) ∧
      c * modulus B δ r η <
      max (Real.sqrt (risk m s w N K Y δ r η 1)) (Real.sqrt (risk m s w N K Y δ (-r) (-η) 0)) := by
  have pos (δ a : ℝ) (hp : a^2 < risk m s w N K Y δ r 0 1) :
      ∀ᶠ η in 𝓝 (0:ℝ), a^2 < risk m s w N K Y δ r η 1 :=
    (risk_cont m s w N K Y δ r 1).continuousAt.eventually (eventually_gt_nhds hp)
  have neg (δ a : ℝ) (hq : a^2 < risk m s w N K Y δ (-r) 0 0) :
      ∀ᶠ η in 𝓝 (0:ℝ), a^2 < risk m s w N K Y δ (-r) (-η) 0 := by
    have he := (risk_cont m s w N K Y δ (-r) 0).comp (continuous_id.neg)
    exact he.continuousAt.eventually (eventually_gt_nhds (by simpa using hq))
  have b (η : ℝ) : c * modulus B 0 r η ≤ c :=
    (mul_le_mul_of_nonneg_left (modulus_base _ _ _) hc).trans_eq (mul_one c)
  have a (η : ℝ) : c * modulus B (1/10) r η ≤ c * (19/20) :=
    mul_le_mul_of_nonneg_left (modulus_alt hB hr hrm η) hc
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  refine (eventually_lt_nhds hr).and ?_
  rcases one_of_four s w N K Y h with hp|hq|hu|hv
  · exact (pos _ _ hp).mono fun η hη => ⟨0, Or.inl rfl,
      lt_of_lt_of_le ((b η).trans_lt (rms_of_strict hη)) (le_max_left _ _)⟩
  · exact (neg _ _ hq).mono fun η hη => ⟨0, Or.inl rfl,
      lt_of_lt_of_le ((b η).trans_lt (rms_of_strict hη)) (le_max_right _ _)⟩
  · exact (pos _ _ hu).mono fun η hη => ⟨1/10, Or.inr rfl,
      lt_of_lt_of_le ((a η).trans_lt (rms_of_strict hη)) (le_max_left _ _)⟩
  · exact (neg _ _ hv).mono fun η hη => ⟨1/10, Or.inr rfl,
      lt_of_lt_of_le ((a η).trans_lt (rms_of_strict hη)) (le_max_right _ _)⟩

/-- If the output has additional randomness conditional on the terminal
row, Y and W denote its first and second conditional moments. -/
def risk2 (m : ℕ) (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y W : ι → ℝ)
    (δ r η u : ℝ) : ℝ :=
  ∑ i ∈ s, w i * density m (N i) (K i) δ r η * (W i - 2*u*Y i + u^2)

theorem risk_le_risk2 {m : ℕ} {δ r η : ℝ}
    (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y W : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∀ i ∈ s, Y i^2 ≤ W i)
    (hd : δ = 0 ∨ δ = 1/10) (hr : r^2 < 1) (he : η^2 < 1) (u : ℝ) :
    risk m s w N K Y δ r η u ≤ risk2 m s w N K Y W δ r η u := by
  have hd' : 0 ≤ δ ∧ 0 ≤ 1-δ := by rcases hd with rfl|rfl <;> norm_num
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i hi) ?_)
  · linarith only [hW i hi]
  · refine prod_nonneg fun j _ => add_nonneg ?_ ?_
    · exact mul_nonneg hd'.2 (word_nonneg he _ _)
    · exact mul_nonneg hd'.1 (word_nonneg hr _ _)

/-- The lower bound survives arbitrary conditional output distributions
with finite second moments. The same row moments are used in each law. -/
theorem transfer_moments {m : ℕ} {B r c : ℝ} (hB : (m:ℝ) ≤ B) (hr : 0 < r)
    (hr' : r^2 < 1) (hrm : (m:ℝ)*r^2 =16) (hc : 0 ≤ c)
    (s : Finset ι) (w : ι → ℝ) (N K : ι → ℕ → ℕ) (Y W : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∀ i ∈ s, Y i^2 ≤ W i)
    (h : (3+(19/20)^2)*c^2 <
      ∑ i ∈ s, w i * ((3+density m (N i) (K i) (1/10) r 0)*(Y i-1)^2 +
                       (3+density m (N i) (K i) (1/10) (-r) 0)*(Y i)^2)/2) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η < r ∧ ∃ δ : ℝ, (δ = 0 ∨ δ = 1/10) ∧
      c * modulus B δ r η <
      max (Real.sqrt (risk2 m s w N K Y W δ r η 1)) (Real.sqrt (risk2 m s w N K Y W δ (-r) (-η) 0)) := by
  have he : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  refine ((transfer hB hr hrm hc s w N K Y h).and he).mono ?_
  rintro η ⟨⟨hlt,δ,hd,hδ⟩,hη⟩
  have hη' : η^2 < 1 := by nlinarith
  refine ⟨hlt,δ,hd,lt_of_lt_of_le hδ (max_le_max (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_))⟩
  · exact risk_le_risk2 s w N K Y W hw hW hd hr' hη' 1
  · exact risk_le_risk2 s w N K Y W hw hW hd (by rw [neg_sq]; exact hr')
      (by rw [neg_sq]; exact hη') 0

end ThresholdHC.Universal.Likelihood
