import ThresholdHC.Revisits.RevisitRisk
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Any estimator near the five-flip coefficient must allow long visits

A common gap law works against every decision tree, including every
private randomization over these trees with integrable squared losses.
The total count on a label includes all visits to it, consecutive or not.
-/

noncomputable section
namespace ThresholdHC.Revisits.Envelope
open MeasureTheory

def strong (m : ℕ) : ℝ := 2.9 / Real.sqrt m
def weak (m : ℕ) : ℝ := 1/(1000000*m)

def modulus (B : ℝ) (m : ℕ) : ℝ :=
  (124/125) * min 1 (1 / (weak m / 2 * Real.sqrt B)) +
  (1/125) * min 1 (1 / (strong m / 2 * Real.sqrt B))

theorem parameters {m : ℕ} (hm : 39 ≤ m) :
    0 < weak m ∧ weak m < strong m ∧ strong m < 1 ∧
    (m:ℝ) * (strong m)^2 = (2.9:ℝ)^2 := by
  have hm' : (39:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hs : 2.9 < Real.sqrt m := by
    nlinarith [Real.sqrt_nonneg m, Real.sq_sqrt hp.le]
  have hs' : Real.sqrt m ≤ m := by nlinarith [Real.sq_sqrt hp.le]
  unfold strong weak
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rwa [div_lt_iff₀ (by positivity), one_mul]
  · rw [div_pow, Real.sq_sqrt hp.le, mul_div_cancel₀ _ hp.ne']

theorem modulus_le {m : ℕ} (hm : 39 ≤ m) {B : ℝ} (hb : (m:ℝ) ≤ B) :
    modulus B m ≤ 124/125 + 2/(2.9*125) := by
  have hm' : (39:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have h : 2.9/2 ≤ strong m / 2 * Real.sqrt B := by
    calc
      _ = strong m / 2 * Real.sqrt m := by unfold strong; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by unfold strong; positivity)
  have he := (min_le_right (1:ℝ) _).trans (one_div_le_one_div_of_le (by norm_num) h)
  unfold modulus
  linarith only [he, min_le_left (1:ℝ) (1 / (weak m / 2 * Real.sqrt B))]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The expected squared loss over the private seed and the observations. -/
def risk {m : ℕ} (p : Ω → Plan m) (r η θ : ℝ) :=
  ∫ a, (p a).mse r η θ ∂μ

/-- Both experiments have the same supplied gap distribution. Only the signs
differ. The policy may depend on the budget and that distribution. -/
theorem long_visit {B : ℝ} (hb : 39 ≤ B) (p : Ω → Plan ⌊B⌋₊)
    (legal : ∀ a, (p a).legal (⌊B⌋₊/7) (fun _ => 0) ⌊B⌋₊)
    (ip : Integrable (fun a => (p a).mse (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1) μ)
    (im : Integrable (fun a => (p a).mse (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0) μ) :
    0.50060 * modulus B ⌊B⌋₊ <
      max (Real.sqrt (risk μ p (strong ⌊B⌋₊) (weak ⌊B⌋₊) 1))
        (Real.sqrt (risk μ p (-strong ⌊B⌋₊) (-weak ⌊B⌋₊) 0)) := by
  let m := ⌊B⌋₊
  let r := strong m
  let η := weak m
  have hm : 39 ≤ m := Nat.le_floor (by norm_num; assumption)
  obtain ⟨h₀,h₁,_,he⟩ := parameters hm
  have hr : 0 < r := h₀.trans h₁
  let c := (1-η)^m * cert r m 1 1 1 1
  have hc : (0.50060 * (124/125 + 2/(2.9*125)))^2 < c :=
    cert_root hm hr he (show η = 1/(1000000*m) from rfl)
  have hi : ∫ _ : Ω, 2*c ∂μ ≤ ∫ a, ((p a).mse r η 1 + (p a).mse (-r) (-η) 0) ∂μ := by
    apply integral_mono (integrable_const _) (ip.add im)
    intro a
    change 2*c ≤ (p a).mse r η 1 + (p a).mse (-r) (-η) 0
    exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp
      (revisit_bound (p a) hm (by omega) hr he rfl (legal a))
  rw [integral_const, probReal_univ, one_smul, integral_add ip im] at hi
  have hh : c ≤ max (risk μ p r η 1) (risk μ p (-r) (-η) 0) := by
    have e : 2*c ≤ risk μ p r η 1 + risk μ p (-r) (-η) 0 := hi
    linarith only [e, le_max_left (risk μ p r η 1) (risk μ p (-r) (-η) 0),
      le_max_right (risk μ p r η 1) (risk μ p (-r) (-η) 0)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (modulus_le hm (Nat.floor_le (show 0 ≤ B by linarith))) (by norm_num : (0:ℝ) ≤ 0.50060)) ?_
  have g := Real.lt_sqrt_of_sq_lt (hc.trans_le hh)
  rcases max_choice (risk μ p r η 1) (risk μ p (-r) (-η) 0) with h | h <;> rw [h] at g
  · exact g.trans_le (le_max_left _ _)
  · exact g.trans_le (le_max_right _ _)

end ThresholdHC.Revisits.Envelope
end
