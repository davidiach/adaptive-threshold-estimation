import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Discrete heat walk

Here `s` is the absolute balance. The radial tables extend off the lattice to
make identities about the two raw parents meaningful. The only extra mass
used in a transition is the missing edge parent, proved zero below.

We also give a rational lower comparison for Q, yielding the explicit bound
`s² < 9(n+1)` on the support without an appeal to asymptotic scaling.
-/

noncomputable section

namespace ThresholdHC.SharpConstants

/-- Rational recursion in equation (rec), including the missing edge parent. -/
def heatQ (m : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (m + 1 : ℝ)
  | s + 2 => (2 + (m - s : ℝ) * heatQ m s) / (m + s + 2 : ℝ)

def heatRaw (n s : ℕ) : ℝ := (1 - s * heatQ (n+1) s) / (n+1 : ℝ)

def heatMass (n s : ℕ) : ℝ := max 0 (heatRaw n s)

def heatArrival (n s : ℕ) : ℝ :=
  (heatMass n (if s = 0 then 1 else s-1) + heatMass n (s+1)) / 2

def heatContinue (n s : ℕ) : ℝ := heatMass (n+1) s / heatArrival n s

@[simp] theorem heatMass_zero (n : ℕ) : heatMass n 0 = 1 / (n+1 : ℝ) := by
  simp only [heatMass, heatRaw, Nat.cast_zero, zero_mul, sub_zero]
  exact max_eq_right (by positivity)

@[simp] theorem heatMass_one (n : ℕ) : heatMass n 1 = 1 / (n+2 : ℝ) := by
  have he : heatRaw n 1 = 1 / (n+2 : ℝ) := by
    simp only [heatRaw, heatQ, Nat.cast_add, Nat.cast_one, one_mul]
    field_simp
    ring
  exact (congrArg (max 0) he).trans (max_eq_right (by positivity))

theorem heatMass_nonneg (n s : ℕ) : 0 ≤ heatMass n s := le_max_left _ _

theorem heatQ_in (n s : ℕ) :
    heatQ n s = heatQ (n+1) (s+1) - heatRaw n (s+1) := by
  induction s using Nat.twoStepInduction with
  | zero =>
    simp only [heatRaw, heatQ, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  | one =>
    simp only [heatRaw, heatQ, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    field_simp
    ring
  | more s ih _ =>
    rw [heatQ, ih, heatRaw, heatRaw, show s+2+1 = s+1+2 by omega, heatQ]
    push_cast
    field_simp
    ring

theorem heatQ_out (n s : ℕ) :
    heatQ n (s+2) = heatQ (n+1) (s+1) + heatRaw n (s+1) := by
  rw [heatQ, heatQ_in n s, heatRaw]
  push_cast
  field_simp
  ring

/-- The raw heat equation at every nonzero balance. -/
theorem heatRaw_parents (n s : ℕ) :
    heatRaw (n+1) (s+1) = (heatRaw n s + heatRaw n (s+2)) / 2 := by
  unfold heatRaw
  rw [heatQ_in (n+1) s, heatQ_out (n+1) s, heatRaw]
  push_cast
  field_simp
  ring

/-- The second identity used to evaluate the score residual in Section 6. -/
theorem heatRaw_difference (n s : ℕ) :
    (n+1 : ℝ) * (heatRaw n s - heatRaw n (s+2)) / 2 =
      (s+1 : ℝ) * heatRaw (n+1) (s+1) + heatQ (n+2) (s+1) := by
  unfold heatRaw
  rw [heatQ_in (n+1) s, heatQ_out (n+1) s, heatRaw]
  push_cast
  field_simp
  ring

theorem heatQ_nonneg (m s : ℕ) (hs : s ≤ m+2) : 0 ≤ heatQ m s := by
  induction s using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one => rw [heatQ]; positivity
  | more s ih _ =>
    have : (s : ℝ) ≤ m := by exact_mod_cast (show s ≤ m by omega)
    have hq := ih (by omega)
    rw [heatQ]
    positivity

theorem heatMass_le (n s : ℕ) (hs : s ≤ n+2) :
    heatMass n s ≤ 1 / (n+1 : ℝ) := by
  refine max_le (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
  exact sub_le_self _ (mul_nonneg (by positivity) (heatQ_nonneg _ _ (by omega)))

/-- The off-lattice raw parent is strictly negative. -/
theorem heatRaw_edge (n : ℕ) : heatRaw n (n+2) < 0 := by
  have h := heatQ_nonneg (n+1) n (by omega)
  rw [heatRaw, heatQ]
  push_cast
  field_simp
  nlinarith

@[simp] theorem heatMass_edge (n : ℕ) : heatMass n (n+2) = 0 :=
  max_eq_left (heatRaw_edge n).le

/-- If the positive part is zero it stays zero in the outward direction. -/
theorem heatRaw_outward (n s : ℕ) (hs : s ≤ n+1) (h : heatRaw n s ≤ 0) :
    heatRaw n (s+2) < 0 := by
  unfold heatRaw at *
  field_simp at h
  rw [mul_zero] at h
  have hs0 : 0 < (s : ℝ) := by
    cases s
    · norm_num at h
    · positivity
  have hs1 : (s : ℝ) ≤ n+1 := by exact_mod_cast hs
  rw [heatQ]
  push_cast
  apply neg_of_mul_neg_left _ hs0.le
  field_simp
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h
    (mul_nonneg (show 0 ≤ (s:ℝ)+2 by positivity) (sub_nonneg.mpr hs1)), Nat.cast_nonneg (α := ℝ) n]

@[simp] theorem heatArrival_zero (n : ℕ) : heatArrival n 0 = heatMass (n+1) 0 := by
  simp only [heatArrival, ite_true, Nat.zero_add, heatMass_one, heatMass_zero, Nat.cast_add,
    Nat.cast_one]
  ring

theorem heatMass_le_arrival (n s : ℕ) : heatMass (n+1) s ≤ heatArrival n s := by
  cases s with
  | zero => rw [heatArrival_zero]
  | succ s =>
    have ha := heatMass_nonneg n s
    have hb := heatMass_nonneg n (s+2)
    change max 0 (heatRaw (n+1) (s+1)) ≤ (heatMass n s + heatMass n (s+2))/2
    rw [heatRaw_parents]
    exact max_le (by positivity) (div_le_div_of_nonneg_right
      (add_le_add (le_max_right _ _) (le_max_right _ _)) (by norm_num))

theorem heatContinue_mem (n s : ℕ) : heatContinue n s ∈ Set.Icc (0:ℝ) 1 := by
  have hh := heatMass_nonneg (n+1) s
  have ha := heatMass_le_arrival n s
  exact ⟨div_nonneg hh (hh.trans ha), div_le_one_of_le₀ ha (hh.trans ha)⟩

theorem heatContinue_mass (n s : ℕ) :
    heatArrival n s * heatContinue n s = heatMass (n+1) s := by
  by_cases h : heatArrival n s = 0
  · have hh := (heatMass_nonneg (n+1) s).antisymm ((heatMass_le_arrival n s).trans_eq h)
    rw [h, zero_mul, hh]
  exact mul_div_cancel₀ _ h

/-- All exits straddle the zero of the raw table. -/
theorem heatExit_parents (n s : ℕ) (hs : s ≤ n)
    (hex : heatMass (n+1) (s+1) < heatArrival n (s+1)) :
    0 < heatRaw n s ∧ heatRaw n (s+2) < 0 := by
  change heatMass (n+1) (s+1) < (heatMass n s + heatMass n (s+2))/2 at hex
  have ha : 0 < heatRaw n s := by
    by_contra! h
    have hb := heatRaw_outward n s (by omega) h
    rw [show heatMass n s = 0 from max_eq_left h,
      show heatMass n (s+2) = 0 from max_eq_left hb.le] at hex
    linarith [heatMass_nonneg (n+1) (s+1)]
  refine ⟨ha, ?_⟩
  by_contra! hb
  unfold heatMass at hex
  rw [heatRaw_parents, max_eq_right ha.le, max_eq_right hb] at hex
  exact (not_lt_of_ge (le_max_right _ _)) hex

private theorem heatQ_barrier_step (m s : ℝ) (hm : 1 ≤ m) (hs : 0 ≤ s) :
    (s+2)*((s+2)^2+7*m) / ((s+2)^2+3*m)^2 ≤
      (2+(m-s)*(s*(s^2+7*m)/(s^2+3*m)^2))/(m+s+2) := by
  have h : 0 < m := by linarith
  field_simp
  rw [← sub_nonneg]
  have hres : 0 ≤ 4*m*((9*m-1)*(s^2+2*s)^2 +
    (30*m^2+50*m)*(s^2+2*s)+(9*m^3+27*m^2+36*m)) := by
      have : 0 ≤ 9*m-1 := by linarith
      positivity
  convert hres using 1
  ring

/-- A direct lower bound propagated by the rational Q recurrence. -/
theorem heatQ_lower (m s : ℕ) (hm : 1 ≤ m) (hs : s ≤ m+2) :
    (s:ℝ)*(s^2+7*(m:ℝ)) / ((s:ℝ)^2+3*(m:ℝ))^2 ≤ heatQ m s := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  induction s using Nat.twoStepInduction with
  | zero => simp [heatQ]
  | one =>
    rw [heatQ]
    push_cast
    field_simp
    nlinarith
  | more s ih _ =>
    have hs' : (s:ℝ) ≤ m := by exact_mod_cast (show s ≤ m by omega)
    rw [heatQ]
    push_cast
    exact (heatQ_barrier_step _ _ hm' (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hs')) _) (by positivity))

/-- Uniform nonasymptotic confinement of every survivor. -/
theorem heatMass_support (n s : ℕ) (hs : s ≤ n+2) (hp : 0 < heatMass n s) :
    (s:ℝ)^2 < 9 * (n+1:ℝ) := by
  have hr : 0 < heatRaw n s := lt_of_not_ge (fun h => by
    rw [heatMass, max_eq_left h] at hp
    exact lt_irrefl _ hp)
  rw [heatRaw, div_pos_iff_of_pos_right (by positivity), sub_pos] at hr
  have hl := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (heatQ_lower (n+1) s (by omega) (by omega)) (Nat.cast_nonneg s)) hr
  push_cast at hl
  field_simp at hl
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n+1 by positivity)
  linarith

end ThresholdHC.SharpConstants
end

/-! # Heat score recursion, bounds and comparison principle -/

noncomputable section

namespace ThresholdHC.SharpConstants

/-- Tie value. Odd-depth ties are off the lattice. -/
def heatReset (n : ℕ) : ℝ :=
  if n % 2 = 0 then (n+1 : ℝ) * n.choose (n/2) / 2^n else 0

/-- Twice the absolute payment on an exit. Division by zero returns zero
at an unreachable entry, whose value has no effect on a future score. -/
def heatScore : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | n+1, 0 => heatReset (n+1)
  | n+1, s+1 =>
      (heatMass n s * heatScore n s + heatMass n (s+2) * heatScore n (s+2)) /
        (heatMass n s + heatMass n (s+2))

@[simp] theorem heatScore_tie (n : ℕ) : heatScore n 0 = heatReset n := by
  cases n
  · simp [heatScore, heatReset]
  · rfl

theorem heatScore_tie_mass (k : ℕ) :
    heatMass (k+k) 0 * heatScore (k+k) 0 = ((k+k).choose k : ℝ) / 2^(k+k) := by
  rw [heatMass_zero, heatScore_tie, heatReset, ite_eq_left (by omega), show (k+k)/2=k by omega]
  field_simp

theorem heatScore_transport (n s : ℕ) :
    heatArrival n (s+1) * heatScore (n+1) (s+1) =
      (heatMass n s * heatScore n s + heatMass n (s+2) * heatScore n (s+2))/2 := by
  change (heatMass n s + heatMass n (s+2))/2 * heatScore (n+1) (s+1) = _
  rw [heatScore]
  have ha := heatMass_nonneg n s
  have hb := heatMass_nonneg n (s+2)
  by_cases h : heatMass n s + heatMass n (s+2) = 0
  · simp [show heatMass n s = 0 by linarith, show heatMass n (s+2) = 0 by linarith]
  field_simp

/-- An exiting state inherits exactly its sole live parent's score. -/
theorem heatScore_exit (n s : ℕ) (hs : s ≤ n)
    (hex : heatMass (n+1) (s+1) < heatArrival n (s+1)) :
    heatScore (n+1) (s+1) = heatScore n s := by
  obtain ⟨hl, hr⟩ := heatExit_parents n s hs hex
  rw [heatScore, heatMass, heatMass, max_eq_right hl.le, max_eq_left hr.le]
  field_simp
  ring

private theorem central_bound_heat (k : ℕ) :
    (2*k+1:ℝ) * (k.centralBinom:ℝ)^2 ≤ ((4:ℝ)^k)^2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : (k+1:ℝ) * (k+1).centralBinom = 2*(2*k+1)*(k.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast
    rw [pow_succ (4:ℝ) k]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k+1:ℝ)^2 by positivity)
    calc
      _ = (2*((k:ℝ)+1)+1) * ((k+1:ℝ) * (k+1).centralBinom)^2 := by ring
      _ ≤ ((k:ℝ)+1)^2 * ((2*k+1)*(k.centralBinom:ℝ)^2 * 4^2) := by
        rw [h]
        have := mul_nonneg (show (0:ℝ) ≤ 4*(2*k+1) by positivity)
          (sq_nonneg (k.centralBinom:ℝ))
        linarith
      _ ≤ _ := by rw [mul_pow]; gcongr

theorem heatReset_bounds (n : ℕ) :
    0 ≤ heatReset n ∧ heatReset n ≤ Real.sqrt (n+1) := by
  unfold heatReset
  split
  next h =>
    refine ⟨by positivity, Real.le_sqrt_of_sq_le ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
    rw [show 2*k/2=k by omega, pow_mul, show (2:ℝ)^2=4 by norm_num,
      ← Nat.centralBinom_eq_two_mul_choose]
    push_cast
    field_simp
    exact central_bound_heat k
  next => exact ⟨le_rfl, Real.sqrt_nonneg _⟩

/-- Uniform nonasymptotic bound, valid also at the stopping boundary. -/
theorem heatScore_bounds (n s : ℕ) :
    0 ≤ heatScore n s ∧ heatScore n s ≤ Real.sqrt (n+1) := by
  induction n generalizing s with
  | zero =>
    rw [heatScore]
    split <;> norm_num
  | succ n ih =>
    cases s with
    | zero => rw [heatScore_tie]; exact heatReset_bounds _
    | succ s =>
      have ha := heatMass_nonneg n s
      have hb := heatMass_nonneg n (s+2)
      obtain ⟨hl, hl'⟩ := ih s
      obtain ⟨hr, hr'⟩ := ih (s+2)
      rw [heatScore]
      refine ⟨by positivity, ?_⟩
      rcases (add_nonneg ha hb).eq_or_lt with hz | hp
      · rw [← hz, div_zero]; exact Real.sqrt_nonneg _
      rw [div_le_iff₀ hp, mul_comm (Real.sqrt _), add_mul]
      have h : Real.sqrt (n+1) ≤ Real.sqrt ((n+1:ℕ)+1) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      exact add_le_add (mul_le_mul_of_nonneg_left (hl'.trans h) ha)
        (mul_le_mul_of_nonneg_left (hr'.trans h) hb)

/-- Propagation of lower and upper barriers from any starting row on the
physical lattice. The hypotheses on the two residuals are multiplied
through by arrival mass, so they remain useful near the edge. -/
theorem heatScore_comparison (L U : ℕ → ℕ → ℝ) (N : ℕ)
    (base : ∀ s ≤ N, s % 2 = N % 2 → 0 < heatMass N s → L N s ≤ heatScore N s ∧ heatScore N s ≤ U N s)
    (tie : ∀ n ≥ N, 0 = n % 2 → L n 0 ≤ heatReset n ∧ heatReset n ≤ U n 0)
    (step : ∀ n ≥ N, ∀ s ≤ n, s % 2 = n % 2 → 0 < heatMass (n+1) (s+1) →
      heatArrival n (s+1) * L (n+1) (s+1) ≤
        (heatMass n s * L n s + heatMass n (s+2) * L n (s+2))/2 ∧
      (heatMass n s * U n s + heatMass n (s+2) * U n (s+2))/2 ≤
        heatArrival n (s+1) * U (n+1) (s+1))
    (n : ℕ) (hn : N ≤ n) (s : ℕ) (hs : s ≤ n) (hpar : s % 2 = n % 2) (hp : 0 < heatMass n s) :
    L n s ≤ heatScore n s ∧ heatScore n s ≤ U n s := by
  induction n, hn using Nat.le_induction generalizing s with
  | base => exact base s hs hpar hp
  | succ n hn ih =>
    cases s with
    | zero => rw [heatScore_tie]; exact tie _ (by omega) hpar
    | succ s =>
      have ha := hp.trans_le (heatMass_le_arrival _ _)
      obtain ⟨hl, hu⟩ := step n hn s (by omega) (by omega) hp
      have hw : ∀ i ≤ n+2, i % 2 = n % 2 →
          heatMass n i * L n i ≤ heatMass n i * heatScore n i ∧
          heatMass n i * heatScore n i ≤ heatMass n i * U n i := by
        intro i hi hne
        rcases (heatMass_nonneg n i).eq_or_lt with hz | h
        · simp [← hz]
        have hi' : i ≤ n := by
          by_contra hn'
          rw [show i = n+2 by omega, heatMass_edge] at h
          exact lt_irrefl _ h
        exact ⟨mul_le_mul_of_nonneg_left (ih i hi' hne h).1 h.le,
          mul_le_mul_of_nonneg_left (ih i hi' hne h).2 h.le⟩
      obtain ⟨hl₁, hu₁⟩ := hw s (by omega) (by omega)
      obtain ⟨hl₂, hu₂⟩ := hw (s+2) (by omega) (by omega)
      have ht := heatScore_transport n s
      exact ⟨le_of_mul_le_mul_left (by linarith) ha, le_of_mul_le_mul_left (by linarith) ha⟩

end ThresholdHC.SharpConstants
end

/-! # Integral representation of the rational heat tables -/

noncomputable section

open Real

namespace ThresholdHC.SharpConstants

private theorem heat_ibp (m : ℕ) (s : ℝ) :
    (m+1:ℝ) * (∫ v in (0:ℝ)..π/2, cos v ^ m * sin v * cos (s*v)) +
      s * (∫ v in (0:ℝ)..π/2, cos v ^ (m+1) * sin (s*v)) = 1 := by
  have hd (v : ℝ) : HasDerivAt (fun t => -(cos t ^ (m+1) * cos (s*t)))
      ((m+1:ℝ) * (cos v ^ m * sin v * cos (s*v)) +
        s * (cos v ^ (m+1) * sin (s*v))) v := by
    have hc : HasDerivAt (fun t : ℝ => s*t) (s*1) v :=
      (hasDerivAt_id v).const_mul s
    convert (((Real.hasDerivAt_cos v).pow (m+1)).mul hc.cos).neg using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem heat_sin_step (m s : ℕ) :
    (m+s+2:ℝ) * (∫ v in (0:ℝ)..π/2, cos v ^ m * sin (((s:ℝ)+2)*v)) -
    (m-s:ℝ) * (∫ v in (0:ℝ)..π/2, cos v ^ m * sin ((s:ℝ)*v)) = 2 := by
  calc
    _ = (2*(m+1:ℝ)) * (∫ v in (0:ℝ)..π/2, cos v ^ m * sin v * cos (((s:ℝ)+1)*v)) +
        (2*(s+1:ℝ)) * (∫ v in (0:ℝ)..π/2, cos v ^ (m+1) * sin (((s:ℝ)+1)*v)) := by
      simp only [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro v _
        dsimp
        rw [show ((s:ℝ)+2)*v=((s:ℝ)+1)*v+v by ring, sin_add,
          show (s:ℝ)*v=((s:ℝ)+1)*v-v by ring, sin_sub, pow_succ]
        ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    _ = _ := by linarith [heat_ibp m (s+1)]

/-- The recurrence computes the defining sine transform for every m,s. -/
theorem heatQ_integral (m s : ℕ) :
    heatQ m s = ∫ v in (0:ℝ)..π/2, cos v ^ m * sin ((s:ℝ)*v) := by
  induction s using Nat.twoStepInduction with
  | zero => simp [heatQ]
  | one =>
    have h := heat_ibp m 0
    simp only [zero_mul, Real.cos_zero, mul_one, add_zero] at h
    simp only [heatQ, Nat.cast_one, one_mul]
    rw [div_eq_iff (by positivity), mul_comm]
    exact h.symm
  | more s ih _ =>
    rw [heatQ, ih, div_eq_iff (by positivity)]
    push_cast
    linarith [heat_sin_step m s]

/-- Integration by parts gives exactly the raw table whose positive
part supplies survival probabilities. -/
theorem heatRaw_integral (n s : ℕ) :
    heatRaw n s = ∫ v in (0:ℝ)..π/2, cos v ^ n * sin v * cos ((s:ℝ)*v) := by
  rw [heatRaw, heatQ_integral, div_eq_iff (by positivity)]
  linarith [heat_ibp n s]

end ThresholdHC.SharpConstants
end

/-! # Tie accuracy via finite Wallis bounds -/

noncomputable section
open Real

namespace ThresholdHC.SharpConstants

theorem heatReset_wallis (k : ℕ) :
    heatReset (2*k)^2 * Wallis.W k = 2*k+1 := by
  have hc : ((2*k).choose k : ℝ) * k.factorial * k.factorial = (2*k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
    rw [show 2*k-k=k by omega] at h
    exact_mod_cast h
  rw [heatReset, ite_eq_left (by omega), show 2*k/2=k by omega, Wallis.W_eq_factorial_ratio,
    show 4*k=2*k*2 by omega, pow_mul (2:ℝ) (2*k) 2]
  push_cast
  field_simp
  rw [← hc]
  ring

theorem heatReset_sq_bounds (n : ℕ) (hn : 0 = n % 2) :
    (n+1:ℝ)*(2/π) ≤ heatReset n ^ 2 ∧ heatReset n ^ 2 ≤ (n+2:ℝ)*(2/π) := by
  obtain ⟨k, rfl⟩ : ∃ k, n=2*k := ⟨n/2, by omega⟩
  have h := heatReset_wallis k
  have hl := mul_le_mul_of_nonneg_left (Wallis.W_le k) (sq_nonneg (heatReset (2*k)))
  have hu := mul_le_mul_of_nonneg_left (Wallis.le_W k) (sq_nonneg (heatReset (2*k)))
  rw [h] at hl hu
  push_cast
  constructor
  · field_simp
    linarith
  field_simp at hu ⊢
  linarith

/-- Uniform tie error with the stronger decay order stated in Section 6. -/
theorem heatReset_approx_scaled (n : ℕ) (hn : 0 = n % 2) :
    |heatReset n - √(n+1) * √(2/π)| * √(n+1) ≤ 1 := by
  obtain ⟨hl,hu⟩ := heatReset_sq_bounds n hn
  have hp := (heatReset_bounds n).1
  have he : (√(n+1:ℝ)*√(2/π))^2 = (n+1:ℝ) * (2/π) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hs : √(n+1:ℝ)*√(2/π) ≤ heatReset n := by nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  have hq : 0 < √(2/π) := by positivity
  apply le_of_mul_le_mul_left _ hq
  have hq' : 2/π ≤ √(2/π) :=
    Real.le_sqrt_self_iff.mpr ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hs)]

theorem heatReset_approx (n : ℕ) (hn : 0 = n % 2) :
    |heatReset n - √(n+1) * √(2/π)| ≤ 1 := by
  exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (by simp))).trans
    (heatReset_approx_scaled n hn)

end ThresholdHC.SharpConstants
end

/-!
# Exact laws of the heat walk

A row is indexed by the counts `u,v` of heads and tails. Incoming mass
adds the two possible last flips, with zero substituted for an absent
parent. Tilting a row by the likelihood is valid also at drift ±1.
-/

noncomputable section

namespace ThresholdHC.SharpConstants

/-- Absolute balance and its sign. -/
def heatAbs (u v : ℕ) := (u-v) + (v-u)

def heatDir (u v : ℕ) : ℝ := if v < u then 1 else if u < v then -1 else 0

def heatLike (x : ℝ) (u v : ℕ) := (1+x)^u * (1-x)^v

/-- Mass on arrival before any continuation decision. -/
def heatIncoming (x : ℝ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :=
  ((if u = 0 then 0 else (1+x) * F (u-1) v) +
    (if v = 0 then 0 else (1-x) * F u (v-1))) / 2

def heatRow (n : ℕ) (F : ℕ → ℕ → ℝ) := ∑ u ∈ Finset.range (n+1), F u (n-u)

/-- Recursively propagated probabilities after all decisions in a row. -/
def heatLive (x : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, u, v => if u + v = 0 then 1 else 0
  | n+1, u, v => heatIncoming x (heatLive x n) u v * heatContinue n (heatAbs u v)

/-- Natural stops in transition from row n to row n+1. -/
def heatStop (x : ℝ) (n u v : ℕ) :=
  heatIncoming x (heatLive x n) u v * (1 - heatContinue n (heatAbs u v))

def heatPay (n u v : ℕ) := heatDir u v * heatScore n (heatAbs u v) / 2

/-- Unstopped binomial mass at the same drift. -/
def heatFree (x : ℝ) (n u v : ℕ) := heatLike x u v * ((n.choose u : ℝ) / 2^n)

theorem heatAbs_symm (u v : ℕ) : heatAbs u v = heatAbs v u := by
  unfold heatAbs
  omega

theorem heatDir_symm (u v : ℕ) : heatDir u v = -heatDir v u := by
  unfold heatDir
  split_ifs <;> norm_num
  all_goals omega

theorem heatDir_bound (u v : ℕ) : |heatDir u v| ≤ 1 := by
  unfold heatDir
  split_ifs <;> norm_num

theorem heatLike_nonneg {x : ℝ} (hx : |x| ≤ 1) (u v : ℕ) : 0 ≤ heatLike x u v :=
  mul_nonneg (pow_nonneg (by linarith [(abs_le.mp hx).1]) _)
    (pow_nonneg (by linarith [(abs_le.mp hx).2]) _)

theorem heatRow_congr {n : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ u v, u+v=n → F u v = G u v) : heatRow n F = heatRow n G := by
  refine Finset.sum_congr rfl fun u hu => h _ _ ?_
  simp only [Finset.mem_range] at hu
  omega

theorem heatRow_le {n : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ u v, u+v=n → F u v ≤ G u v) : heatRow n F ≤ heatRow n G := by
  refine Finset.sum_le_sum fun u hu => h _ _ ?_
  simp only [Finset.mem_range] at hu
  omega

theorem heatRow_add (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    heatRow n (fun u v => F u v + G u v) = heatRow n F + heatRow n G :=
  Finset.sum_add_distrib

theorem heatRow_sub (n : ℕ) (F G : ℕ → ℕ → ℝ) :
    heatRow n (fun u v => F u v - G u v) = heatRow n F - heatRow n G :=
  Finset.sum_sub_distrib _ _

theorem heatRow_mul (n : ℕ) (F : ℕ → ℕ → ℝ) (c : ℝ) :
    heatRow n (fun u v => F u v * c) = heatRow n F * c := (Finset.sum_mul ..).symm

theorem heatRow_incoming (x : ℝ) (n : ℕ) (F : ℕ → ℕ → ℝ) :
    heatRow (n+1) (heatIncoming x F) = heatRow n F := by
  unfold heatRow heatIncoming
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_range_succ',
    Finset.sum_range_succ (fun i => if n+1-i = 0 then (0:ℝ) else (1-x)*F i (n+1-i-1))]
  have h : ∀ i ∈ Finset.range (n+1),
      (if n+1-i = 0 then (0:ℝ) else (1-x)*F i (n+1-i-1)) = (1-x)*F i (n-i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [ite_eq_right_iff.mpr (by intro; omega), show n+1-i-1=n-i by omega]
  rw [Finset.sum_congr rfl h]
  simp only [Nat.succ_ne_zero, ite_false, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
    ite_true, Nat.sub_self, add_zero, ← Finset.mul_sum]
  ring

theorem heatIncoming_tilt (x : ℝ) (u v : ℕ) (F : ℕ → ℕ → ℝ) :
    heatIncoming x (fun a b => heatLike x a b * F a b) u v =
      heatLike x u v * heatIncoming 0 F u v := by
  cases u <;> cases v <;> simp [heatIncoming, heatLike, pow_succ] <;> ring

/-- Indexing by counts is equivalent to taking the two radial parents. -/
theorem heatIncoming_radial (n u v : ℕ) (hn : u+v=n+1) (F : ℕ → ℝ) (he : F (n+2) = 0) :
    heatIncoming 0 (fun a b => F (heatAbs a b)) u v =
      (F (if heatAbs u v = 0 then 1 else heatAbs u v - 1) + F (heatAbs u v + 1))/2 := by
  have aux : ∀ a b, a+b=n+1 → b ≤ a →
      heatIncoming 0 (fun i j => F (heatAbs i j)) a b =
        (F (if heatAbs a b = 0 then 1 else heatAbs a b - 1) + F (heatAbs a b + 1))/2 := by
    intro a b hab hba
    have h₁ : heatAbs (a-1) b = if heatAbs a b = 0 then 1 else heatAbs a b - 1 := by
      unfold heatAbs
      split <;> omega
    simp only [heatIncoming, ite_eq_right (show a ≠ 0 by omega), add_zero, one_mul,
      sub_zero, h₁]
    by_cases hb : b = 0
    · rw [ite_eq_left hb, show heatAbs a b+1=n+2 by unfold heatAbs; omega, he]
    rw [ite_eq_right hb, show heatAbs a (b-1)=heatAbs a b+1 by unfold heatAbs; omega]
  rcases le_total v u with huv | huv
  · exact aux u v hn huv
  have h := aux v u (by omega) huv
  simp only [heatIncoming, add_zero, sub_zero, one_mul] at h ⊢
  rw [heatAbs_symm u v, heatAbs_symm (u-1) v, heatAbs_symm u (v-1), add_comm]
  exact h

theorem heatIncoming_congr {F G : ℕ → ℕ → ℝ} {n u v : ℕ} (x : ℝ)
    (hn : u+v=n+1) (h : ∀ a b, a+b=n → F a b = G a b) :
    heatIncoming x F u v = heatIncoming x G u v := by
  unfold heatIncoming
  split_ifs
  · rfl
  · rw [h u (v-1) (by omega)]
  · rw [h (u-1) v (by omega)]
  · rw [h (u-1) v (by omega), h u (v-1) (by omega)]

theorem heatLive_eq (x : ℝ) (n u v : ℕ) (hn : u+v=n) :
    heatLive x n u v = heatLike x u v * heatMass n (heatAbs u v) := by
  induction n generalizing u v with
  | zero =>
    obtain ⟨rfl,rfl⟩ : u=0 ∧ v=0 := by omega
    simp [heatLive, heatLike, heatAbs]
  | succ n ih =>
    rw [heatLive]
    have hi : heatIncoming x (heatLive x n) u v =
        heatIncoming x (fun a b => heatLike x a b * heatMass n (heatAbs a b)) u v := by
      exact heatIncoming_congr x hn ih
    rw [hi, heatIncoming_tilt, heatIncoming_radial _ _ _ hn _ (heatMass_edge _)]
    exact (mul_assoc ..).trans (congrArg (heatLike x u v * ·) (heatContinue_mass _ _))

/-- The fair-flip survivor probabilities are exactly the prescribed table. -/
theorem heatLive_fair (n u v : ℕ) (hn : u+v=n) :
    heatLive 0 n u v = heatMass n (heatAbs u v) := by
  simp [heatLive_eq 0 n u v hn, heatLike]

theorem heatIncoming_eq (x : ℝ) (n u v : ℕ) (hn : u+v=n+1) :
    heatIncoming x (heatLive x n) u v = heatLike x u v * heatArrival n (heatAbs u v) := by
  have hi : heatIncoming x (heatLive x n) u v =
      heatIncoming x (fun a b => heatLike x a b * heatMass n (heatAbs a b)) u v := by
    exact heatIncoming_congr x hn (heatLive_eq x n)
  rw [hi, heatIncoming_tilt, heatIncoming_radial _ _ _ hn _ (heatMass_edge _)]
  rfl

theorem heatStop_add_live (x : ℝ) (n u v : ℕ) :
    heatStop x n u v + heatLive x (n+1) u v = heatIncoming x (heatLive x n) u v := by
  rw [heatStop, heatLive]
  ring

theorem heatStop_nonneg {x : ℝ} (hx : |x| ≤ 1) (n u v : ℕ) (hn : u+v=n+1) :
    0 ≤ heatStop x n u v := by
  rw [heatStop, heatIncoming_eq _ _ _ _ hn]
  exact mul_nonneg (mul_nonneg (heatLike_nonneg hx _ _)
    ((heatMass_nonneg _ _).trans (heatMass_le_arrival _ _)))
    (sub_nonneg.mpr (heatContinue_mem _ _).2)

theorem heatRow_stop_add_live (x : ℝ) (n : ℕ) :
    heatRow (n+1) (heatStop x n) + heatRow (n+1) (heatLive x (n+1)) =
      heatRow n (heatLive x n) := by
  rw [← heatRow_add]
  simp only [heatStop_add_live, heatRow_incoming]

theorem heatFree_step (x : ℝ) (n u v : ℕ) (hn : u+v=n+1) :
    heatFree x (n+1) u v = heatIncoming x (heatFree x n) u v := by
  unfold heatFree
  rw [heatIncoming_tilt, heatIncoming]
  apply congrArg (heatLike x u v * ·)
  cases u with
  | zero =>
    simp [show v ≠ 0 by omega, pow_succ]
    ring
  | succ u =>
    by_cases h : v=0
    · have h' : u=n := by omega
      simp [h, h', pow_succ]
      ring
    simp [h, pow_succ, Nat.choose_succ_succ]
    ring

theorem heatFree_total (x : ℝ) (n : ℕ) : heatRow n (heatFree x n) = 1 := by
  induction n with
  | zero => simp [heatRow, heatFree, heatLike]
  | succ n ih =>
    rw [heatRow_congr (fun u v h => heatFree_step x n u v h), heatRow_incoming]
    exact ih

end ThresholdHC.SharpConstants
end

/-!
# Signed heat transport

The signed mass evolves like the unrestricted majority sign. Both
receive exactly the same central-binomial source at every departure
from a tie. Hence the finite-depth identity can be used without having
to evaluate a generating function at the limit.
-/

noncomputable section

namespace ThresholdHC.SharpConstants

/-- Expected payment at the next depth, including natural stops at the cap. -/
def heatPaid (x : ℝ) (n : ℕ) :=
  heatRow (n+1) (fun u v => heatStop x n u v * heatPay (n+1) u v)

/-- The signed weight still being carried by the walk, in payment units. -/
def heatCarried (x : ℝ) (n : ℕ) :=
  heatRow n (fun u v => heatLive x n u v * heatPay n u v)

private theorem incoming_signed (x : ℝ) (F : ℕ → ℕ → ℝ) (u v : ℕ)
    (ht : ∀ k, u = k+1 → v = k+1 → (1+x)*F k (k+1) = (1-x)*F (k+1) k) :
    heatIncoming x F u v * heatDir u v =
      heatIncoming x (fun a b => F a b * heatDir a b) u v +
      heatIncoming 1 (fun a b => if a = b then F a b else 0) u v * ((1+x)/2) -
      heatIncoming (-1) (fun a b => if a = b then F a b else 0) u v * ((1-x)/2) := by
  cases u with
  | zero =>
    cases v with
    | zero => simp [heatIncoming]
    | succ v =>
      cases v <;> simp [heatIncoming, heatDir] <;> ring
  | succ u =>
    cases v with
    | zero => cases u <;> simp [heatIncoming, heatDir] ; ring
    | succ v =>
      simp only [heatIncoming, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rcases lt_trichotomy u v with h | rfl | h
      · have hv : heatDir (u+1) (v+1) = -1 := by unfold heatDir; split_ifs <;> first | rfl | omega
        have hu : heatDir u (v+1) = -1 := by unfold heatDir; split_ifs <;> first | rfl | omega
        rw [hv, hu, ite_eq_right (show u ≠ v+1 by omega)]
        by_cases he : u+1 = v
        · subst v; simp [heatDir]; ring
        rw [ite_eq_right he, show heatDir (u+1) v = -1 by unfold heatDir; split_ifs <;> first | rfl | omega]
        ring
      · simp [heatDir]
        linarith [ht u rfl rfl]
      · have hv : heatDir (u+1) (v+1) = 1 := by unfold heatDir; split_ifs <;> first | rfl | omega
        have hu : heatDir (u+1) v = 1 := by unfold heatDir; split_ifs <;> first | rfl | omega
        rw [hv, hu, ite_eq_right (show u+1 ≠ v by omega)]
        by_cases he : u = v+1
        · subst u; simp [heatDir]; ring
        rw [ite_eq_right he, show heatDir u (v+1) = 1 by unfold heatDir; split_ifs <;> first | rfl | omega]
        ring

theorem heatRow_signed (x : ℝ) (n : ℕ) (F : ℕ → ℕ → ℝ)
    (ht : ∀ k, k+(k+1)=n → (1+x)*F k (k+1) = (1-x)*F (k+1) k) :
    heatRow (n+1) (fun u v => heatIncoming x F u v * heatDir u v) =
      heatRow n (fun a b => F a b * heatDir a b) +
        heatRow n (fun a b => if a = b then F a b else 0) * x := by
  rw [heatRow_congr (fun u v h => incoming_signed x F u v
    (fun k hu hv => ht k (by omega))), heatRow_sub, heatRow_add, heatRow_mul, heatRow_mul,
    heatRow_incoming, heatRow_incoming, heatRow_incoming]
  ring

theorem heatLike_tie (x : ℝ) (k : ℕ) :
    (1+x)*heatLike x k (k+1) = (1-x)*heatLike x (k+1) k := by
  simp only [heatLike, pow_succ]
  ring

private theorem score_transfer (x : ℝ) (n u v : ℕ) (hn : u+v=n+1) :
    2 * (heatStop x n u v * heatPay (n+1) u v + heatLive x (n+1) u v * heatPay (n+1) u v) =
      heatIncoming x (fun a b => heatLive x n a b * heatScore n (heatAbs a b)) u v *
        heatDir u v := by
  rw [← add_mul, heatStop_add_live, heatIncoming_eq x n u v hn, heatPay]
  by_cases h : heatAbs u v = 0
  · have : u=v := by unfold heatAbs at h; omega
    simp [this, heatDir]
  have hi : heatIncoming x (fun a b => heatLive x n a b * heatScore n (heatAbs a b)) u v =
      heatIncoming x (fun a b => heatLike x a b *
        (heatMass n (heatAbs a b) * heatScore n (heatAbs a b))) u v := by
    refine heatIncoming_congr x hn fun a b hab => ?_
    rw [heatLive_eq _ _ _ _ hab, mul_assoc]
  rw [hi, heatIncoming_tilt,
    heatIncoming_radial n u v hn (fun i => heatMass n i * heatScore n i) (by simp)]
  obtain ⟨s, hs⟩ : ∃ s, heatAbs u v = s+1 := ⟨heatAbs u v-1, by omega⟩
  rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel, ← heatScore_transport]
  ring

theorem heatPaid_step (x : ℝ) (n : ℕ) :
    2 * (heatPaid x n + heatCarried x (n+1)) =
      2 * heatCarried x n + heatRow n (fun a b => if a=b then heatFree x n a b else 0) * x := by
  have ht : ∀ k, k+(k+1)=n →
      (1+x)*(heatLive x n k (k+1)*heatScore n (heatAbs k (k+1))) =
      (1-x)*(heatLive x n (k+1) k*heatScore n (heatAbs (k+1) k)) := by
    intro k hk
    rw [heatLive_eq _ _ _ _ hk, heatLive_eq _ _ _ _ (by omega), heatAbs_symm k (k+1)]
    linear_combination heatMass n (heatAbs (k+1) k) * heatScore n (heatAbs (k+1) k) *
      heatLike_tie x k
  have tie :
      heatRow n (fun a b => if a=b then heatLive x n a b * heatScore n (heatAbs a b) else 0) =
      heatRow n (fun a b => if a=b then heatFree x n a b else 0) := by
    refine heatRow_congr fun a b hab => ?_
    split
    next h =>
      subst b n
      rw [heatLive_eq _ _ _ _ rfl, heatFree, show heatAbs a a = 0 by simp [heatAbs],
        mul_assoc, heatScore_tie_mass]
    next => rfl
  unfold heatPaid heatCarried
  rw [← heatRow_add, mul_comm 2, ← heatRow_mul,
    heatRow_congr (fun u v hn => (mul_comm _ 2).trans (score_transfer x n u v hn)),
    heatRow_signed _ _ _ ht, tie, mul_comm 2, ← heatRow_mul n _ 2]
  congr 1
  apply heatRow_congr
  intros
  unfold heatPay
  ring

theorem heatFree_step_signed (x : ℝ) (n : ℕ) :
    heatRow (n+1) (fun a b => heatFree x (n+1) a b * heatDir a b) =
      heatRow n (fun a b => heatFree x n a b * heatDir a b) +
        heatRow n (fun a b => if a=b then heatFree x n a b else 0) * x := by
  rw [← heatRow_signed]
  · refine heatRow_congr fun a b hab => ?_
    rw [heatFree_step _ _ _ _ hab]
  intro k hk
  have h : n.choose k = n.choose (k+1) := by
    rw [← Nat.choose_symm (show k ≤ n by omega), show n-k = k+1 by omega]
  rw [heatFree, heatFree, h, ← mul_assoc, ← mul_assoc, heatLike_tie]

/-- At every cap, the payment plus carried weight equals the unrestricted
majority sign divided by two. This includes arbitrary real tilts. -/
theorem heat_calibration_finite (x : ℝ) (n : ℕ) :
    2 * ((∑ i ∈ Finset.range n, heatPaid x i) + heatCarried x n) =
      heatRow n (fun a b => heatFree x n a b * heatDir a b) := by
  induction n with
  | zero => simp [heatCarried, heatRow, heatPay, heatDir]
  | succ n ih =>
    rw [Finset.sum_range_succ, heatFree_step_signed]
    linarith [heatPaid_step x n]

end ThresholdHC.SharpConstants
end

/-! # A uniform exponential tail for the heat walk

We use the algebraic support bound from `Heat`. The constants are loose,
but the estimate is uniform over the entire closed drift interval. -/

noncomputable section

namespace ThresholdHC.SharpConstants

private theorem heat_exp_half (t : ℝ) (ht : |t| ≤ 1) :
    1+t ≤ (1+t/2)^2 * Real.exp (-(t^2)/9) := by
  have ha : (1+t/2)^2 ≤ (9:ℝ)/4 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    nlinarith
  calc
    _ ≤ (1+t/2)^2 * (-(t^2)/9 + 1) := by
      linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg t)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg _)

theorem heat_exp_bound (t : ℝ) (ht : |t| ≤ 1) :
    1+t ≤ Real.exp (t - t^2/6) := by
  have hl := (abs_le.mp ht).1
  have hh : |t/2| ≤ 1 := by rw [abs_div]; norm_num; linarith
  have he : 1 + t/2 ≤ Real.exp (t/2 - (t/2)^2/9) := by
    refine (heat_exp_half _ hh).trans ?_
    have he := Real.add_one_le_exp (t/2/2)
    calc
      _ ≤ Real.exp (t/2/2)^2 * Real.exp (-((t/2)^2)/9) := by
        gcongr <;> linarith
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        push_cast
        ring_nf
  refine (heat_exp_half _ ht).trans ?_
  calc
    _ ≤ Real.exp (t/2 - (t/2)^2/9)^2 * Real.exp (-(t^2)/9) := by
      gcongr; linarith
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      push_cast
      ring_nf

theorem heatLike_bound {x : ℝ} (hx : |x| ≤ 1) (u v : ℕ) :
    heatLike x u v ≤ Real.exp (((u:ℝ)-v)*x - (u+v:ℝ)*x^2/6) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ := heat_exp_bound _ hx
  have h₂ : 1-x ≤ Real.exp (-x - (-x)^2/6) := by
    simpa [sub_eq_add_neg] using heat_exp_bound (-x) (by rwa [abs_neg])
  unfold heatLike
  calc
    _ ≤ Real.exp (x-x^2/6)^u * Real.exp (-x-(-x)^2/6)^v := by
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) h₁ _)
        (pow_le_pow_left₀ (by linarith) h₂ _) (pow_nonneg (by linarith) _) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf

theorem heatAbs_real (u v : ℕ) : (heatAbs u v : ℝ) = |(u:ℝ)-v| := by
  unfold heatAbs
  rcases le_total u v with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem heatLive_nonneg {x : ℝ} (hx : |x| ≤ 1) (n u v : ℕ) (hn : u+v=n) :
    0 ≤ heatLive x n u v := by
  rw [heatLive_eq _ _ _ _ hn]
  exact mul_nonneg (heatLike_nonneg hx _ _) (heatMass_nonneg _ _)

theorem heatLive_support {x : ℝ} {n u v : ℕ} (hn : u+v=n) (hp : heatLive x n u v ≠ 0) :
    (heatAbs u v:ℝ) ≤ 3 * Real.sqrt (n+1) := by
  rw [heatLive_eq _ _ _ _ hn] at hp
  have hm := heatMass_support n (heatAbs u v) (by unfold heatAbs; omega)
    (lt_of_le_of_ne (heatMass_nonneg _ _) (right_ne_zero_of_mul hp).symm)
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity),
    Real.sqrt_nonneg (n+1:ℝ)]

theorem heatLive_bound {x : ℝ} (hx : |x| ≤ 1) (n u v : ℕ) (hn : u+v=n) :
    heatLive x n u v ≤ Real.exp (55-(n:ℝ)*x^2/8) / (n+1:ℝ) := by
  by_cases hp : heatLive x n u v = 0
  · rw [hp]; positivity
  have hs := heatLive_support hn hp
  rw [heatAbs_real] at hs
  have h₁ : ((u:ℝ)-v)*x ≤ 3 * Real.sqrt (n+1) * |x| := by
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h₂ : 3 * Real.sqrt (n+1) * |x| ≤ 55+(n:ℝ)*x^2/24 := by
    have h := sq_nonneg (Real.sqrt (n+1) * |x| - 36)
    rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity), sq_abs] at h
    nlinarith [sq_le_sq.mpr (show |x| ≤ |(1:ℝ)| by rwa [abs_one])]
  have h₃ : heatLike x u v ≤ Real.exp (55-(n:ℝ)*x^2/8) := by
    refine (heatLike_bound hx _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [← Nat.cast_add, hn]
    linarith
  rw [heatLive_eq _ _ _ _ hn, div_eq_mul_one_div]
  exact mul_le_mul h₃ (heatMass_le _ _ (by unfold heatAbs; omega)) (heatMass_nonneg _ _)
    (Real.exp_pos _).le

theorem heatLive_count (x : ℝ) (n : ℕ) :
    (((Finset.range (n+1)).filter (fun u => heatLive x n u (n-u) ≠ 0)).card : ℝ) ≤
      4 * Real.sqrt (n+1) := by
  let k := ⌊3 * Real.sqrt (n+1)⌋₊
  have hi : ((Finset.range (n+1)).filter (fun u => heatLive x n u (n-u) ≠ 0)) ⊆
      Finset.Icc ((n-k)/2) ((n+k)/2) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    have h : heatAbs u (n-u) ≤ k := Nat.le_floor (heatLive_support (by omega) hu.2)
    unfold heatAbs at h
    rw [Finset.mem_Icc]
    omega
  have h₁ := Finset.card_le_card hi
  rw [Nat.card_Icc] at h₁
  calc
    _ ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (h₁.trans (by omega : (n+k)/2+1-(n-k)/2 ≤ k+1))
    _ ≤ _ := by
      push_cast
      have hk : (k:ℝ) ≤ 3 * Real.sqrt (n+1) := Nat.floor_le (by positivity)
      linarith [Real.one_le_sqrt.mpr (show (1:ℝ) ≤ n+1 by simp)]

/-- The survivor probability estimate of Lemma (survive), with an
explicit absolute constant. -/
theorem heat_tail {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    heatRow n (heatLive x n) ≤ 4 * Real.exp 55 * Real.exp (-(x^2)/8)^n /
      Real.sqrt (n+1) := by
  let S := (Finset.range (n+1)).filter (fun u => heatLive x n u (n-u) ≠ 0)
  rw [heatRow, ← Finset.sum_filter_of_ne (p := fun u => heatLive x n u (n-u) ≠ 0)
    (fun u _ h => h)]
  calc
    _ ≤ ∑ _u ∈ S, Real.exp (55-(n:ℝ)*x^2/8) / (n+1:ℝ) := by
      refine Finset.sum_le_sum fun u hu => heatLive_bound hx _ _ _ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      omega
    _ = (S.card:ℝ) * (Real.exp (55-(n:ℝ)*x^2/8) / (n+1:ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * Real.sqrt (n+1) * (Real.exp (55-(n:ℝ)*x^2/8) / (n+1:ℝ)) :=
      mul_le_mul_of_nonneg_right (heatLive_count x n) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, mul_assoc 4 (Real.exp _), ← Real.exp_add,
        show 55+(n:ℝ)*(-(x^2)/8)=55-(n:ℝ)*x^2/8 by ring]
      field_simp
      rw [Real.sq_sqrt (by positivity)]

end ThresholdHC.SharpConstants
end

/-!
# Exact calibration of the uncapped heat walk

All expectations below sum the discrete state probabilities of the recursive
law. We establish total stopping probability one and absolute integrability
before summing signed payments. The finite signed transport identity with the
unrestricted walk yields the result even at the deterministic endpoints.
-/

noncomputable section

open Filter Topology

namespace ThresholdHC.SharpConstants

theorem heatRow_abs_le {n : ℕ} {F G : ℕ → ℕ → ℝ}
    (h : ∀ u v, u+v=n → |F u v| ≤ G u v) : |heatRow n F| ≤ heatRow n G :=
  (Finset.abs_sum_le_sum_abs _ _).trans (heatRow_le (F := fun u v => |F u v|) h)

theorem heatPay_bound (n u v : ℕ) :
    |heatPay n u v| ≤ Real.sqrt (n+1) / 2 := by
  obtain ⟨hl,hu⟩ := heatScore_bounds n (heatAbs u v)
  rw [heatPay, abs_div, abs_mul, abs_of_nonneg hl, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul (heatDir_bound u v) hu hl zero_le_one).trans_eq (one_mul _)) (by norm_num)

theorem heatCarried_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |heatCarried x n| ≤ 4 * Real.exp 55 * Real.exp (-(x^2)/8)^n := by
  have hs : 0 < Real.sqrt (n+1) := by positivity
  refine le_trans (b := heatRow n (fun u v => heatLive x n u v * Real.sqrt (n+1))) ?_ ?_
  · refine heatRow_abs_le fun u v hn => ?_
    have hl := heatLive_nonneg hx _ _ _ hn
    rw [abs_mul, abs_of_nonneg hl]
    exact mul_le_mul_of_nonneg_left ((heatPay_bound _ _ _).trans (by linarith)) hl
  rw [heatRow_mul]
  exact (le_div_iff₀ hs).mp (heat_tail hx n)

theorem heatAbsPaid_bound {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    heatRow (n+1) (fun u v => heatStop x n u v * |heatPay (n+1) u v|) ≤
      4 * Real.exp 55 * Real.exp (-(x^2)/8)^n := by
  refine le_trans (b := heatRow (n+1)
    (fun u v => heatIncoming x (heatLive x n) u v * Real.sqrt (n+1))) ?_ ?_
  · refine heatRow_le fun u v hn => ?_
    have hp : Real.sqrt ((n+1:ℕ)+1) / 2 ≤ Real.sqrt (n+1) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, Real.sq_sqrt (by positivity)]
      push_cast
      linarith
    have hl := heatLive_nonneg hx _ _ _ hn
    have he := heatStop_nonneg hx _ _ _ hn
    rw [← heatStop_add_live]
    exact mul_le_mul (le_add_of_nonneg_right hl) ((heatPay_bound _ _ _).trans hp)
      (abs_nonneg _) (add_nonneg he hl)
  rw [heatRow_mul, heatRow_incoming]
  exact (le_div_iff₀ (by positivity)).mp (heat_tail hx n)

theorem heatPaid_abs_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    |heatPaid x n| ≤ heatRow (n+1) (fun u v => heatStop x n u v * |heatPay (n+1) u v|) := by
  refine heatRow_abs_le fun u v hn => ?_
  rw [abs_mul, abs_of_nonneg (heatStop_nonneg hx _ _ _ hn)]

private theorem heat_geometric {x : ℝ} (hx : x ≠ 0) :
    Real.exp (-(x^2)/8) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hx])

/-- Absolute integrability over every depth and every terminal state. -/
theorem heat_integrable {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    Summable (fun n => heatRow (n+1)
      (fun u v => heatStop x n u v * |heatPay (n+1) u v|)) := by
  refine Summable.of_nonneg_of_le (fun n => (abs_nonneg _).trans (heatPaid_abs_le hx n))
    (heatAbsPaid_bound hx) ?_
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le (heat_geometric hx0)).mul_left _

theorem heat_stop_finite (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, heatRow (i+1) (heatStop x i)) +
      heatRow n (heatLive x n) = 1 := by
  induction n with
  | zero => simp [heatRow, heatLive]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, heatRow_stop_add_live]
    exact ih

theorem heat_stops {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    HasSum (fun n => heatRow (n+1) (heatStop x n)) 1 := by
  have hnn : ∀ n, 0 ≤ heatRow (n+1) (heatStop x n) := by
    intro n
    refine Finset.sum_nonneg fun u hu => heatStop_nonneg hx _ _ _ ?_
    simp only [Finset.mem_range] at hu
    omega
  have hl : ∀ n, 0 ≤ heatRow n (heatLive x n) := by
    intro n
    refine Finset.sum_nonneg fun u hu => heatLive_nonneg hx _ _ _ ?_
    simp only [Finset.mem_range] at hu
    omega
  have hb (n : ℕ) :
      heatRow n (heatLive x n) ≤ 4 * Real.exp 55 * Real.exp (-(x^2)/8)^n := by
    exact (heat_tail hx n).trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by simp)))
  have ht : Tendsto (fun n => heatRow n (heatLive x n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hl hb
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.exp_pos _).le (heat_geometric hx0)).const_mul (4 * Real.exp 55)
  have hs : Summable (fun n => ‖heatRow (n+1) (heatStop x n)‖) := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (heat_geometric hx0)).mul_left (4 * Real.exp 55))
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn n)]
    linarith [hb n, heatRow_stop_add_live x n, hl (n+1)]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs]
  have ht' := ht.const_sub 1
  rw [sub_zero] at ht'
  exact ht'.congr (fun n => by
    linarith [heat_stop_finite x n])

private theorem heatFree_wrong_sign {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0)
    (n u v : ℕ) (hn : u+v=n) :
    |heatFree x n u v * heatDir u v - heatFree x n u v * (if 0<x then 1 else -1)| ≤
      heatFree 0 n u v * (2 * Real.exp (-(x^2)/8)^n) := by
  let d : ℝ := if 0<x then 1 else -1
  have hf : 0 ≤ heatFree 0 n u v := by simp [heatFree, heatLike]; positivity
  by_cases he : heatDir u v = d
  · rw [he]; simp only [d, sub_self, abs_zero]; positivity
  have hwrong : ((u:ℝ)-v)*x ≤ 0 := by
    rcases lt_or_gt_of_ne hx0 with h|h
    · have h' : v ≤ u := by
        by_contra! h'
        apply he
        simp [heatDir, d, h', not_lt.mpr h'.le, not_lt.mpr h.le]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast h')) h.le
    have h' : u ≤ v := by
      by_contra! h'
      apply he
      simp [heatDir, d, h', h]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h')) h.le
  have hb : heatLike x u v ≤ Real.exp (-(x^2)/8)^n := by
    rw [← Real.exp_nat_mul]
    refine (heatLike_bound hx _ _).trans (Real.exp_le_exp.mpr ?_)
    rw [← Nat.cast_add, hn]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]
  have hf' : heatFree x n u v = heatLike x u v * heatFree 0 n u v := by
    simp [heatFree, heatLike]
  have hd : |heatDir u v - d| ≤ 2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (heatDir_bound u v)
    unfold d
    split <;> rw [abs_le] <;> constructor <;> linarith
  rw [← mul_sub, abs_mul, hf', abs_of_nonneg (mul_nonneg (heatLike_nonneg hx _ _) hf)]
  calc
    _ ≤ Real.exp (-(x^2)/8)^n * heatFree 0 n u v * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb hf) hd (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- An explicit finite-cap error estimate at any nonzero drift. -/
theorem heat_bias {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) (n : ℕ) :
    |(∑ i ∈ Finset.range n, heatPaid x i) - (if 0<x then 1 else -1)/2| ≤
      (1 + 4 * Real.exp 55) * Real.exp (-(x^2)/8)^n := by
  have h := heatRow_abs_le (n := n) (F := fun u v => heatFree x n u v * heatDir u v -
    heatFree x n u v * (if 0<x then 1 else -1))
    (G := fun u v => heatFree 0 n u v * (2 * Real.exp (-(x^2)/8)^n))
    (heatFree_wrong_sign hx hx0 n)
  rw [heatRow_sub, heatRow_mul, heatRow_mul, heatFree_total, heatFree_total,
    ← heat_calibration_finite] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hc,hd⟩ := abs_le.mp (heatCarried_bound hx n)
  rw [abs_le]
  constructor <;> linarith

/-- The expected natural payment at any fixed nonzero drift is exactly
half its sign. The law uses the same reset and averaging at all drifts. -/
theorem heat_calibration {x : ℝ} (hx : |x| ≤ 1) (hx0 : x ≠ 0) :
    HasSum (heatPaid x) ((if 0<x then 1 else -1)/2) := by
  have hs : Summable (fun n => ‖heatPaid x n‖) := by
    simp only [Real.norm_eq_abs]
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (heatPaid_abs_le hx)
      (heat_integrable hx hx0)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs, tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => abs_nonneg _) (heat_bias hx hx0)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.exp_pos _).le (heat_geometric hx0)).const_mul (1 + 4 * Real.exp 55)

end ThresholdHC.SharpConstants
end
