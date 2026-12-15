import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import ThresholdHC.SharpConstants.BoundaryScore
import ThresholdHC.SharpConstants.HeatWalk

/-! # Integrability, square-root work and Wald's identity for the heat walk -/

noncomputable section
open Real Filter Topology

namespace ThresholdHC.SharpConstants

/-- Probability of the natural stop at time n+1. -/
def heatExitProb (x : ℝ) (n : ℕ) := heatRow (n+1) (heatStop x n)

/-- Work and second moment as sums of terminal-state expectations. -/
def heatWork (x : ℝ) := ∑' n : ℕ, heatExitProb x n * (n+1:ℝ)

def heatPaidSq (x : ℝ) (n : ℕ) :=
  heatRow (n+1) (fun u v => heatStop x n u v * (heatPay (n+1) u v)^2)

def heatSecond (x : ℝ) := ∑' n : ℕ, heatPaidSq x n

theorem heatExitProb_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ heatExitProb x n := by
  unfold heatExitProb
  refine Finset.sum_nonneg fun u hu => heatStop_nonneg hx _ _ _ ?_
  simp only [Finset.mem_range] at hu
  omega

theorem heatSurvival_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ heatRow n (heatLive x n) := by
  refine Finset.sum_nonneg fun u hu => heatLive_nonneg hx _ _ _ ?_
  simp only [Finset.mem_range] at hu
  omega

theorem heatSurvival_summable {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    Summable (fun n : ℕ => heatRow n (heatLive x n) * (n+1:ℝ)) := by
  let q := exp (-(x^2)/8)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero h0])
  have hp : 0 < q := exp_pos _
  have hs : Summable (fun n : ℕ => (n:ℝ) * q^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hp]; exact hq)
  have hs' := (hs.add (summable_geometric_of_lt_one hp.le hq)).mul_left (4*exp 55)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (heatSurvival_nonneg hx _) (by positivity))
    (fun n => ?_) hs'
  have hb : heatRow n (heatLive x n) ≤ 4*exp 55*q^n :=
    (heat_tail hx n).trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by simp)))
  exact (mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ n+1 by positivity)).trans_eq (by ring)

theorem heatWork_hasSum {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    HasSum (fun n : ℕ => heatExitProb x n * (n+1:ℝ)) (heatWork x) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (heatExitProb_nonneg hx _) (by positivity))
    (fun n => mul_le_mul_of_nonneg_right ?_ (by positivity)) (heatSurvival_summable hx h0)
  rw [← heatRow_stop_add_live]
  exact le_add_of_nonneg_right (heatSurvival_nonneg hx _)

theorem heatPaidSq_bounds {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ heatPaidSq x n ∧ heatPaidSq x n ≤ heatExitProb x n * (n+1:ℝ) := by
  constructor
  · unfold heatPaidSq
    refine Finset.sum_nonneg fun u hu => mul_nonneg (heatStop_nonneg hx _ _ _ ?_) (sq_nonneg _)
    simp only [Finset.mem_range] at hu
    omega
  rw [heatExitProb, ← heatRow_mul]
  refine heatRow_le fun u v hn => mul_le_mul_of_nonneg_left ?_ (heatStop_nonneg hx _ _ _ hn)
  have h := pow_le_pow_left₀ (abs_nonneg _) (heatPay_bound (n+1) u v) 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at h
  push_cast at h
  linarith

theorem heatSecond_hasSum {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    HasSum (heatPaidSq x) (heatSecond x) :=
  (Summable.of_nonneg_of_le (fun n => (heatPaidSq_bounds hx n).1)
    (fun n => (heatPaidSq_bounds hx n).2) (heatWork_hasSum hx h0).summable).hasSum

private theorem heat_log_bound {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) :
    -log (1 - exp (-(x^2)/8)) ≤ 4*log (2/x) := by
  let q := exp (-(x^2)/8)
  have hq : 1/2 ≤ q := by
    unfold q
    linarith [Real.add_one_le_exp (-(x^2)/8), show x^2 ≤ 1 by nlinarith]
  have hi : (1+x^2/8) * q ≤ 1 := by
    refine le_trans (b := exp (x^2/8)*q) (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (x^2/8)]) (exp_pos _).le) ?_
    unfold q
    rw [← Real.exp_add, show x^2/8 + -(x^2)/8 = 0 by ring, Real.exp_zero]
  have hl : (x/2)^4 ≤ 1-q := by
    have := mul_le_mul_of_nonneg_left hq (sq_nonneg x)
    nlinarith [mul_le_mul_of_nonneg_left (show x^2 ≤ 1 by nlinarith) (sq_nonneg x)]
  have he := Real.log_le_log (by positivity) hl
  rw [Real.log_pow, Real.log_div h0.ne' (by norm_num)] at he
  rw [Real.log_div (by norm_num) h0.ne']
  push_cast at he
  unfold q at he
  linarith

/-- Explicit logarithmic bound for the expected square root of the
stopping time, uniform in every finite cap. -/
theorem heat_sqrt_work {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, heatExitProb x n * √(n+1:ℝ)) ≤
      32 * exp 55 * log (2/x) := by
  let q := exp (-(x^2)/8)
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have hq : 1/2 ≤ q := by
    unfold q
    linarith [Real.add_one_le_exp (-(x^2)/8), show x^2 ≤ 1 by nlinarith]
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let f (n : ℕ) := q^(n+1)/(n+1:ℝ)
  have hfs : HasSum f (-log (1-q)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hq0]; exact hq1)
  have hb : (∑ n ∈ Finset.range N, heatExitProb x n * √(n+1:ℝ)) +
      heatRow N (heatLive x N) * √(N:ℝ) ≤ 8*exp 55*(∑ n ∈ Finset.range N, f n) := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hr : 0 < √(n+1:ℝ) := by positivity
      have hh : √(n+1:ℝ) - √(n:ℝ) ≤ 1/√(n+1:ℝ) := by
        rw [le_div_iff₀ hr]
        have := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
        nlinarith [mul_le_mul_of_nonneg_left this (sqrt_nonneg (n:ℝ)), Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity), Real.sq_sqrt (Nat.cast_nonneg n)]
      have ht : heatRow n (heatLive x n) * (√(n+1:ℝ)-√(n:ℝ)) ≤ 8*exp 55*f n := by
        calc
          _ ≤ 4 * exp 55 * q^n / √(n+1:ℝ) * (1/√(n+1:ℝ)) :=
            mul_le_mul_of_nonneg_left hh (heatSurvival_nonneg hx' n) |>.trans
              (mul_le_mul_of_nonneg_right (heat_tail hx' n) (by positivity))
          _ = 4 * exp 55 * q^n / (n+1:ℝ) := by
            rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by positivity), mul_one]
          _ ≤ _ := by
            unfold f
            rw [pow_succ]
            field_simp
            linarith
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      unfold heatExitProb at *
      rw [← heatRow_stop_add_live x n] at ht ih
      linarith
  have ha := hfs.summable.sum_le_tsum (Finset.range N) (fun n _ => by unfold f; positivity)
  rw [hfs.tsum_eq] at ha
  have ht := mul_le_mul_of_nonneg_left (ha.trans (heat_log_bound h0 hx))
    (show (0:ℝ) ≤ 8*exp 55 by positivity)
  linarith [mul_nonneg (heatSurvival_nonneg hx' N) (sqrt_nonneg (N:ℝ))]

end ThresholdHC.SharpConstants
end

/-!
# Pointwise moment errors at natural exits

Both estimates hold with a common constant independent of drift. The
first contains the extra factor of absolute balance used when pairing
reflected exits. The second compares squared payment with duration.
-/

noncomputable section

open Real

namespace ThresholdHC.SharpConstants

theorem heatStop_davis_exit {x : ℝ} (hx : |x| ≤ 1) {n u v : ℕ} (hn : u+v=n+1)
    (hp : 0 < heatStop x n u v) :
    heatMass (n+1) (heatAbs u v) < heatArrival n (heatAbs u v) := by
  rw [eq_sub_of_add_eq (heatStop_add_live x n u v),
    heatIncoming_eq _ _ _ _ hn, heatLive_eq _ _ _ _ hn, ← mul_sub] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (heatLike_nonneg hx _ _))

private theorem davis_sign_exit {n u v : ℕ}
    (hex : heatMass (n+1) (heatAbs u v) < heatArrival n (heatAbs u v)) :
    |heatDir u v| = 1 ∧ (u:ℝ)-v = heatDir u v * (heatAbs u v : ℝ) := by
  rcases lt_trichotomy u v with h | h | h
  · simp [heatDir, heatAbs, h, h.not_gt, Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le]
  · subst v
    simp [heatAbs] at hex
  · simp [heatDir, heatAbs, h, Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le]

private theorem davis_moment_errors {s R t K M : ℝ} (hk : 0 < K) (hm : 0 < M) (ht : 1 ≤ t)
    (hs : 0 ≤ s) (hr : 0 ≤ R) (h1 : |s-davisAlpha*t| ≤ 1+K) (h2 : |R-davisBeta*t| ≤ M) :
    |s - (davisAlpha/davisBeta) * R| * s ≤
      (1+K+davisAlpha/davisBeta*M) * (davisAlpha+1+K) * t ∧
    |R^2 - davisBeta^2*t^2| ≤ M * (2*davisBeta+M) * t := by
  have ha := davisAlpha_pos
  have hb := davisBeta_pos
  have ht0 : 0 < t := by linarith
  constructor
  · have he : s - davisAlpha/davisBeta * R =
        (s-davisAlpha*t) - davisAlpha/davisBeta * (R-davisBeta*t) := by field_simp; ring
    rw [he, mul_assoc]
    have hu : s ≤ (davisAlpha+1+K)*t := by
      nlinarith [(abs_le.mp h1).2]
    apply mul_le_mul _ hu hs (by positivity)
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (div_pos ha hb)]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (div_pos ha hb).le)
  · rw [← mul_pow, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ R + davisBeta*t),
      mul_assoc]
    have hu : R + davisBeta*t ≤ (2*davisBeta+M)*t := by
      nlinarith [(abs_le.mp h2).2]
    rw [mul_comm (R + davisBeta*t)]
    exact mul_le_mul h2 hu (by positivity) hm.le

theorem heat_moment_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ), |x| ≤ 1 → ∀ n u v : ℕ, u+v=n+1 → 0 < heatStop x n u v →
      |((u:ℝ)-v) - (davisAlpha/davisBeta) * (2 * heatPay (n+1) u v)| * heatAbs u v ≤
        C * √(n+1:ℝ) ∧
      |4 * (heatPay (n+1) u v)^2 - davisBeta^2 * (n+1:ℝ)| ≤ C * √(n+1:ℝ) := by
  obtain ⟨K,hk,h1⟩ := heatExit_davis_bound
  obtain ⟨M,hm,h2⟩ := heatScore_davis_exit
  have ha := davisAlpha_pos
  have hb := davisBeta_pos
  refine ⟨max ((1+K+davisAlpha/davisBeta*M) * (davisAlpha+1+K)) (M * (2*davisBeta+M)),
    by positivity, ?_⟩
  intro x hx n u v hn hp
  have he := heatStop_davis_exit hx hn hp
  obtain ⟨hd,hs⟩ := davis_sign_exit he
  have hs' : heatAbs u v ≤ n+1 := by unfold heatAbs; omega
  have hpar : heatAbs u v % 2 = (n+1) % 2 := by unfold heatAbs; omega
  have ht : 1 ≤ √(n+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
  have he1 := (h1 n _ hs' he).trans (add_le_add_right (div_le_self hk.le ht) 1)
  have he2 := h2 n _ hs' hpar he
  obtain ⟨hl,hu⟩ := davis_moment_errors hk hm ht (Nat.cast_nonneg _) (heatScore_bounds _ _).1 he1 he2
  constructor
  · have eq : ((u:ℝ)-v) - (davisAlpha/davisBeta) * (2 * heatPay (n+1) u v) =
        heatDir u v * ((heatAbs u v:ℝ) - davisAlpha/davisBeta * heatScore (n+1) (heatAbs u v)) := by
      rw [hs, heatPay]
      ring
    rw [eq, abs_mul, hd, one_mul]
    exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  · have eq : 4 * (heatPay (n+1) u v)^2 = heatScore (n+1) (heatAbs u v)^2 := by
      rw [heatPay, div_pow, mul_pow, ← sq_abs (heatDir u v), hd]
      ring
    rw [eq]
    rw [sq_sqrt (by positivity)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))

end ThresholdHC.SharpConstants
end

/-! # Wald identity and reflection inequality at heat-walk exits -/

noncomputable section
open Real Filter Topology

namespace ThresholdHC.SharpConstants

def heatDisplacement (x : ℝ) (n : ℕ) :=
  heatRow (n+1) (fun u v => heatStop x n u v * ((u:ℝ)-v))

private theorem displacement_incoming (x : ℝ) (F : ℕ → ℕ → ℝ) (u v : ℕ) :
    heatIncoming x F u v * ((u:ℝ)-v) =
      heatIncoming x (fun a b => F a b * ((a:ℝ)-b)) u v +
      heatIncoming 1 F u v * ((1+x)/2) - heatIncoming (-1) F u v * ((1-x)/2) := by
  cases u <;> cases v <;> simp [heatIncoming] <;> ring

private theorem heat_displacement_step (x : ℝ) (n : ℕ) :
    heatDisplacement x n + heatRow (n+1) (fun u v => heatLive x (n+1) u v * ((u:ℝ)-v)) =
      heatRow n (fun u v => heatLive x n u v * ((u:ℝ)-v)) + heatRow n (heatLive x n) * x := by
  rw [heatDisplacement, ← heatRow_add]
  simp only [← add_mul, heatStop_add_live]
  rw [heatRow_congr (fun u v _ => displacement_incoming x (heatLive x n) u v),
    heatRow_sub, heatRow_add, heatRow_mul, heatRow_mul,
    heatRow_incoming, heatRow_incoming, heatRow_incoming]
  ring

theorem heat_wald_finite (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, heatDisplacement x i) +
      heatRow n (fun u v => heatLive x n u v * ((u:ℝ)-v)) =
    ((∑ i ∈ Finset.range n, heatExitProb x i * (i+1:ℝ)) +
      heatRow n (heatLive x n) * n) * x := by
  induction n with
  | zero => simp [heatRow]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    rw [← heatRow_stop_add_live x n] at ih
    have h := heat_displacement_step x n
    rw [← heatRow_stop_add_live x n] at h
    unfold heatExitProb at *
    linarith

theorem heat_wald {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, heatDisplacement x i) atTop
      (𝓝 (heatWork x * x)) := by
  have ht := (heatSurvival_summable hx h0).tendsto_atTop_zero
  have hn : Tendsto (fun n : ℕ => heatRow n (heatLive x n) * n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (heatSurvival_nonneg hx n) (by positivity))
      (fun n => mul_le_mul_of_nonneg_left (by simp) (heatSurvival_nonneg hx n)) ht
  have hz : Tendsto (fun n => heatRow n (fun u v => heatLive x n u v * ((u:ℝ)-v)))
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hn
    rw [← heatRow_mul]
    refine heatRow_abs_le fun u v huv => ?_
    have hl := heatLive_nonneg hx _ _ _ huv
    rw [abs_mul, abs_of_nonneg hl]
    apply mul_le_mul_of_nonneg_left _ hl
    rw [← huv, Nat.cast_add, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  have hw := (((heatWork_hasSum hx h0).tendsto_sum_nat.add hn).mul_const x).sub hz
  rw [add_zero, sub_zero] at hw
  exact hw.congr (fun n => (eq_sub_iff_add_eq.mpr (heat_wald_finite x n)).symm)

/-- Posterior sign imbalance for a pair of reflected paths, with no division
and hence no singularity at the deterministic endpoint. -/
private theorem heat_power_pair {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) (s : ℕ) :
    (1+x)^s - (1-x)^s ≤ x * s * ((1+x)^s + (1-x)^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hm := pow_le_pow_left₀ (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1+x by linarith) s
    have hp := mul_nonneg (mul_nonneg (sq_nonneg x) (show (0:ℝ) ≤ s+1 by positivity))
      (sub_nonneg.mpr hm)
    rw [pow_succ, pow_succ]
    push_cast
    linarith

theorem heatLike_pair {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) (u v : ℕ) :
    |heatLike x u v - heatLike x v u| ≤
      (heatLike x u v + heatLike x v u) * (x * heatAbs u v) := by
  have aux (a b : ℕ) (h : b ≤ a) : |heatLike x a b - heatLike x b a| ≤
      (heatLike x a b + heatLike x b a) * (x * heatAbs a b) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : heatAbs (b+s) b = s := by unfold heatAbs; omega
    rw [he, heatLike, heatLike, pow_add, pow_add]
    have hn := mul_nonneg (pow_nonneg (show 0 ≤ 1+x by linarith) b)
      (pow_nonneg (show 0 ≤ 1-x by linarith) b)
    have hm := pow_le_pow_left₀ (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1+x by linarith) s
    rw [abs_of_nonneg]
    · linarith only [mul_le_mul_of_nonneg_left (heat_power_pair h0 hx s) hn]
    · linarith only [mul_le_mul_of_nonneg_left hm hn]
  rcases le_total v u with h|h
  · exact aux u v h
  rw [abs_sub_comm, add_comm, heatAbs_symm]
  exact aux v u h

theorem heatStop_pair {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) (n u v : ℕ) (hn : u+v=n+1) :
    |heatStop x n u v - heatStop x n v u| ≤
      (heatStop x n u v + heatStop x n v u) * (x * heatAbs u v) := by
  rw [heatStop, heatStop, heatIncoming_eq _ _ _ _ hn, heatIncoming_eq _ _ _ _ (by omega),
    heatAbs_symm v u]
  have ha := (heatMass_nonneg (n+1) (heatAbs u v)).trans (heatMass_le_arrival _ _)
  have hc := sub_nonneg.mpr (heatContinue_mem n (heatAbs u v)).2
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (heatLike_pair h0 hx u v) ha) hc]

theorem heatRow_reflect (n : ℕ) (F : ℕ → ℕ → ℝ) :
    heatRow n (fun u v => F v u) = heatRow n F := by
  unfold heatRow
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_range] at hu
  rw [Nat.add_sub_cancel, show n-(n-u)=u by omega]

/-- Reflection turns a uniform absolute error in an odd payment into a
bound proportional to the drift times the expected absolute balance. -/
theorem heat_reflected_error {x K : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1)
    (n : ℕ) (F : ℕ → ℕ → ℝ) (hodd : ∀ u v, F v u = -F u v)
    (hbound : ∀ u v, u+v=n+1 → 0 < heatStop x n u v → |F u v| * heatAbs u v ≤ K) :
    |heatRow (n+1) (fun u v => heatStop x n u v * F u v)| ≤ heatExitProb x n * (x*K) := by
  let G (u v : ℕ) := heatStop x n u v * F u v
  have hx' : |x| ≤ 1 := by rw [abs_of_nonneg h0]; exact hx
  have h : |heatRow (n+1) (fun u v => G u v + G v u)| ≤
      heatRow (n+1) (fun u v => (heatStop x n u v + heatStop x n v u)*(x*K)) := by
    refine heatRow_abs_le fun u v hn => ?_
    have hn' : v+u=n+1 := by omega
    have ha := heatStop_nonneg hx' n u v hn
    have hb := heatStop_nonneg hx' n v u hn'
    unfold G
    rw [hodd u v, mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul]
    rcases (add_nonneg ha hb).eq_or_lt with hz | hp
    · simp [show heatStop x n u v=0 by linarith, show heatStop x n v u=0 by linarith]
    have hk : |F u v| * heatAbs u v ≤ K := by
      rcases ha.eq_or_lt with h|h
      · have ho := hbound v u hn' (by linarith)
        rw [hodd u v, abs_neg, heatAbs_symm v u] at ho
        exact ho
      exact hbound u v hn h
    refine (mul_le_mul_of_nonneg_right (heatStop_pair h0 hx _ _ _ hn) (abs_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hk (mul_nonneg hp.le h0)]
  rw [heatRow_add, heatRow_reflect _ G, heatRow_mul, heatRow_add,
    heatRow_reflect _ (heatStop x n)] at h
  change |heatRow (n+1) G| ≤ heatRow (n+1) (heatStop x n) * (x*K)
  rw [abs_le] at h ⊢
  constructor <;> linarith

end ThresholdHC.SharpConstants
end

/-! # Capped heat-work and score estimates for integration over drift laws -/

noncomputable section
open Real Filter Topology

namespace ThresholdHC.SharpConstants

/-- Expected number of flips at a deterministic cap N. -/
def heatCappedWork (x : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, heatRow n (heatLive x n)

/-- Expected squared payment through natural exits up to and including N. -/
def heatCappedSecond (x : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, heatPaidSq x n

@[fun_prop] theorem continuous_heatCappedWork (N : ℕ) :
    Continuous (fun x => heatCappedWork x N) := by
  unfold heatCappedWork heatRow
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u hu => ?_
  simp only [Finset.mem_range] at hu
  simp_rw [heatLive_eq _ _ _ _ (show u+(n-u)=n by omega), heatLike]
  fun_prop

@[fun_prop] theorem continuous_heatCappedSecond (N : ℕ) :
    Continuous (fun x => heatCappedSecond x N) := by
  unfold heatCappedSecond heatPaidSq heatRow
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u hu => ?_
  simp only [Finset.mem_range] at hu
  simp_rw [heatStop, heatIncoming_eq _ _ _ _ (show u+(n+1-u)=n+1 by omega), heatLike]
  fun_prop

theorem heatCappedWork_eq (x : ℝ) (N : ℕ) :
    heatCappedWork x N = (∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ)) +
      heatRow N (heatLive x N) * N := by
  induction N with
  | zero => simp [heatCappedWork]
  | succ N ih =>
    unfold heatCappedWork at *
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← heatRow_stop_add_live x N]
    unfold heatExitProb
    push_cast
    ring

theorem heatCappedWork_neg (x : ℝ) (N : ℕ) :
    heatCappedWork (-x) N = heatCappedWork x N := by
  unfold heatCappedWork
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← heatRow_reflect]
  refine heatRow_congr fun u v hn => ?_
  rw [heatLive_eq _ _ _ _ hn, heatLive_eq _ _ _ _ (by omega), heatAbs_symm v u]
  simp only [heatLike, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem heatCappedWork_tendsto {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    Tendsto (heatCappedWork x) atTop (𝓝 (heatWork x)) := by
  have hn : Tendsto (fun n : ℕ => heatRow n (heatLive x n) * n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (heatSurvival_nonneg hx n) (by positivity))
      (fun n => mul_le_mul_of_nonneg_left (by simp) (heatSurvival_nonneg hx n))
      (heatSurvival_summable hx h0).tendsto_atTop_zero
  have h := (heatWork_hasSum hx h0).tendsto_sum_nat.add hn
  rw [add_zero] at h
  exact h.congr fun n => (heatCappedWork_eq x n).symm

theorem heatCappedSecond_tendsto {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) :
    Tendsto (heatCappedSecond x) atTop (𝓝 (heatSecond x)) :=
  (heatSecond_hasSum hx h0).tendsto_sum_nat

theorem heatCapped_bounds {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    0 ≤ heatCappedSecond x N ∧ heatCappedSecond x N ≤ heatCappedWork x N := by
  rw [heatCappedWork_eq]
  exact ⟨Finset.sum_nonneg fun n _ => (heatPaidSq_bounds hx n).1,
    (Finset.sum_le_sum fun n _ => (heatPaidSq_bounds hx n).2).trans
      (le_add_of_nonneg_right (mul_nonneg (heatSurvival_nonneg hx N) (Nat.cast_nonneg _)))⟩

private theorem heat_sqrt_increment (n : ℕ) :
    1 / √(n+1:ℝ) ≤ 2*(√(n+1:ℝ)-√(n:ℝ)) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√(n+1:ℝ)-√(n:ℝ)), Real.sq_sqrt (Nat.cast_nonneg n),
    Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]

theorem heatCappedWork_sqrt {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    heatCappedWork x N ≤ 8*exp 55*√(N:ℝ) := by
  have hb (n : ℕ) : heatRow n (heatLive x n) ≤ 4*exp 55 * (2*(√(n+1:ℝ)-√(n:ℝ))) := by
    refine (heat_tail hx n).trans ?_
    have hq : exp (-(x^2)/8)^n ≤ 1 := pow_le_one₀ (exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith))
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) hq)
      (heat_sqrt_increment n) (by positivity) (by positivity)
  induction N with
  | zero => simp [heatCappedWork]
  | succ n ih =>
    unfold heatCappedWork at *
    rw [Finset.sum_range_succ]
    push_cast
    linarith [hb n]

private theorem heat_sqrt_series {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (N : ℕ) :
    (∑ n ∈ Finset.range N, exp (-(x^2)/16)^n / √(n+1:ℝ)) ≤ 34/x := by
  let q := exp (-(x^2)/16)
  have hq : 1/2 ≤ q := by
    unfold q
    linarith [Real.add_one_le_exp (-(x^2)/16), show x^2 ≤ 1 by nlinarith]
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hi : (1+x^2/16) * q ≤ 1 := by
    refine le_trans (b := exp (x^2/16)*q) (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (x^2/16)]) hq0.le) ?_
    unfold q
    rw [← Real.exp_add, show x^2/16 + -(x^2)/16 = 0 by ring, Real.exp_zero]
  let g (n : ℕ) := min (√(n:ℝ)) (1/x)
  have hstep (n : ℕ) : q^n/√(n+1:ℝ) ≤ 2*(g (n+1)-g n) + x*q^n := by
    have hm := Real.sqrt_le_sqrt (show (n:ℝ) ≤ n+1 by linarith)
    unfold g
    push_cast
    rcases le_total (√(n+1:ℝ)) (1/x) with h | h
    · rw [min_eq_left h, min_eq_left (hm.trans h)]
      exact (div_le_div_of_nonneg_right (pow_le_one₀ hq0.le hq1.le) (by positivity)).trans
        ((heat_sqrt_increment n).trans (le_add_of_nonneg_right (by positivity)))
    rw [min_eq_right h]
    have hn := sub_nonneg.mpr (min_le_right (√(n:ℝ)) (1/x))
    apply le_trans _ (le_add_of_nonneg_left (mul_nonneg (by norm_num) hn))
    rw [div_le_iff₀ (by positivity), mul_right_comm]
    exact le_mul_of_one_le_left (by positivity) (by linarith [(div_le_iff₀ h0).mp h])
  have hg : (∑ n ∈ Finset.range N, q^n) ≤ 32/x^2 := by
    have hg' := (hasSum_geometric_of_lt_one hq0.le hq1)
    refine (hg'.summable.sum_le_tsum (Finset.range N) (fun n _ => by positivity)).trans ?_
    rw [hg'.tsum_eq, ← one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg x)]
  refine (Finset.sum_le_sum (s := Finset.range N) (fun n _ => hstep n)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub,
    show g 0=0 by simp [g, le_of_lt h0]]
  have hg0 : g N ≤ 1/x := min_le_right _ _
  have hxe : x*(32/x^2)=32/x := by field_simp
  have he : 34/x = 2*(1/x)+32/x := by ring
  linarith [mul_le_mul_of_nonneg_left hg h0.le]

private theorem heat_exp_split {x M : ℝ} {N n : ℕ} (hm : 0 ≤ M)
    (hx : M ≤ x*√(N:ℝ)) (hn : N ≤ n) :
    exp (-(x^2)/8)^n ≤ exp (-(M^2)/16) * exp (-(x^2)/16)^n := by
  have hh := pow_le_pow_left₀ hm hx 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hh
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ n by exact_mod_cast hn) (sq_nonneg x)]

theorem heatCappedWork_exp {x M : ℝ} {N : ℕ} (h0 : 0 < x) (hx : x ≤ 1) (hm : 0 ≤ M)
    (hM : M ≤ x*√(N:ℝ)) :
    0 ≤ heatWork x - heatCappedWork x N ∧
      heatWork x - heatCappedWork x N ≤ 136 * exp 55 * exp (-(M^2)/16) / x := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have ht := (heatCappedWork_tendsto hx' h0.ne').sub_const (heatCappedWork x N)
  have he (n : ℕ) (hn : N ≤ n) :
      heatRow n (heatLive x n) ≤
        (4 * exp 55 * exp (-(M^2)/16)) * (exp (-(x^2)/16)^n / √(n+1:ℝ)) := by
    refine (heat_tail hx' n).trans ?_
    have h := mul_le_mul_of_nonneg_left (heat_exp_split hm hM hn)
      (show 0 ≤ 4 * exp 55 by positivity)
    exact (div_le_div_of_nonneg_right h (show 0 ≤ √(n+1:ℝ) by positivity)).trans_eq (by ring)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    apply sub_nonneg.mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => heatSurvival_nonneg hx' i)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold heatCappedWork
  rw [← Finset.sum_Ico_eq_sub _ hn]
  refine (Finset.sum_le_sum
    (fun i hi => he i (Finset.mem_Ico.mp hi).1)).trans ?_
  rw [← Finset.mul_sum]
  have hsub : Finset.Ico N n ⊆ Finset.range n := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine le_trans (b := 4 * exp 55 * exp (-(M^2)/16) * (34/x)) ?_ (by exact le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => by positivity)).trans (heat_sqrt_series h0 hx n)) (by positivity)

private theorem heat_survivor_work_exp {x M : ℝ} {N : ℕ} (h0 : 0 < x) (hx : x ≤ 1) (hm : 0 ≤ M)
    (hM : M ≤ x*√(N:ℝ)) :
    heatRow N (heatLive x N) * N ≤ 16 * exp 55 * exp (-(M^2)/16) / x := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  let r := √(N:ℝ)
  have hr : r ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr' : r ≤ √(N+1:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hb : (N:ℝ)/√(N+1:ℝ) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hv : x*r * exp (-(x^2)/16)^N ≤ 4 := by
    rw [← Real.exp_nat_mul, show (N:ℝ)*(-(x^2)/16) = -((x*r)^2/16) by rw [mul_pow, hr]; ring,
      Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp ((x*r)^2/16), sq_nonneg (x*r-2)]
  calc
    _ ≤ 4 * exp 55 * exp (-(x^2)/8)^N * ((N:ℝ)/√(N+1:ℝ)) := by
      exact (mul_le_mul_of_nonneg_right (heat_tail hx' N) (Nat.cast_nonneg _)).trans_eq (by ring)
    _ ≤ 4 * exp 55 * (exp (-(M^2)/16) * exp (-(x^2)/16)^N) * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left (heat_exp_split hm hM le_rfl) (by positivity)) hb
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ h0]
      linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*exp 55*exp (-(M^2)/16) by positivity)]

theorem heatCappedSecond_exp {x M : ℝ} {N : ℕ} (h0 : 0 < x) (hx : x ≤ 1) (hm : 0 ≤ M)
    (hM : M ≤ x*√(N:ℝ)) :
    0 ≤ heatSecond x - heatCappedSecond x N ∧
      heatSecond x - heatCappedSecond x N ≤ 152 * exp 55 * exp (-(M^2)/16) / x := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have ht := (heatCappedSecond_tendsto hx' h0.ne').sub_const (heatCappedSecond x N)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop N] with n hn
    apply sub_nonneg.mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun i _ _ => (heatPaidSq_bounds hx' i).1)
  have he : heatSecond x - heatCappedSecond x N ≤
      heatWork x - ∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ) := by
    apply le_of_tendsto_of_tendsto ht
      ((heatWork_hasSum hx' h0.ne').tendsto_sum_nat.sub_const _)
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold heatCappedSecond
    rw [← Finset.sum_Ico_eq_sub _ hn, ← Finset.sum_Ico_eq_sub _ hn]
    exact Finset.sum_le_sum fun i _ => (heatPaidSq_bounds hx' i).2
  have hw := (heatCappedWork_exp h0 hx hm hM).2
  rw [heatCappedWork_eq] at hw
  have hw' := heat_survivor_work_exp h0 hx hm hM
  simp only [div_eq_mul_inv] at hw hw' ⊢
  linarith only [he, hw, hw']

/-- Joint uniform bounds on the capped work and capped second moment.
The estimates also cover N = 0 and deterministic positive drift. -/
theorem heat_caps :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ N : ℕ,
      (0 ≤ heatCappedWork x N ∧ heatCappedWork x N ≤ K * min (√(N:ℝ)) (1/x)) ∧
      (0 ≤ heatCappedSecond x N ∧ heatCappedSecond x N ≤ K * min (√(N:ℝ)) (1/x)) ∧
      ∀ M : ℝ, 0 ≤ M → M ≤ x * √(N:ℝ) →
        |heatCappedWork x N - heatWork x| ≤ K * exp (-(M^2)/16) / x ∧
        |heatCappedSecond x N - heatSecond x| ≤ K * exp (-(M^2)/16) / x := by
  refine ⟨152 * exp 55, by positivity, ?_⟩
  intro x h0 hx N
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  obtain ⟨hl,hu⟩ := heatCapped_bounds hx' N
  have h₁ := (heatCappedWork_exp (N := N) h0 hx (le_refl 0) (by positivity)).1
  have h₂ := (heatCappedWork_exp (N := 0) h0 hx (le_refl 0) (by positivity)).2
  simp [heatCappedWork] at h₂
  have hw : heatCappedWork x N ≤ 152 * exp 55 * min (√(N:ℝ)) (1/x) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · linarith [heatCappedWork_sqrt hx' N, show 0 ≤ exp 55 * √(N:ℝ) by positivity]
    have hp : 0 ≤ exp 55 / x := by positivity
    simp only [div_eq_mul_inv] at hp h₂ ⊢
    linarith
  refine ⟨⟨hl.trans hu,hw⟩, ⟨hl,hu.trans hw⟩, ?_⟩
  intro M hm hM
  obtain ⟨hw₁,hw₂⟩ := heatCappedWork_exp h0 hx hm hM
  obtain ⟨hv₁,hv₂⟩ := heatCappedSecond_exp h0 hx hm hM
  rw [abs_sub_comm, abs_of_nonneg hw₁, abs_sub_comm, abs_of_nonneg hv₁]
  exact ⟨hw₂.trans (by gcongr; norm_num),hv₂⟩

end ThresholdHC.SharpConstants
end

/-!
# Single-coin moments of the heat walk at small drift

Wald's identity and exact calibration compare the expected work to the
signed boundary error. Pairing reflected paths saves one factor of the
drift. Both errors are then controlled by the logarithmic square-root
work estimate. -/

noncomputable section
open Real Filter Topology

namespace ThresholdHC.SharpConstants

theorem heatStop_neg (x : ℝ) (n u v : ℕ) (hn : u+v=n+1) :
    heatStop (-x) n u v = heatStop x n v u := by
  rw [heatStop, heatStop, heatIncoming_eq _ _ _ _ hn, heatIncoming_eq _ _ _ _ (by omega),
    heatAbs_symm v u]
  simp only [heatLike, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem heatPay_reflect (n u v : ℕ) : heatPay n v u = -heatPay n u v := by
  rw [heatPay, heatPay, heatDir_symm v u, heatAbs_symm v u]
  ring

theorem heatExitProb_neg (x : ℝ) (n : ℕ) :
    heatExitProb (-x) n = heatExitProb x n := by
  rw [heatExitProb, heatExitProb, ← heatRow_reflect _ (heatStop x n)]
  exact heatRow_congr (heatStop_neg x n)

theorem heatPaidSq_neg (x : ℝ) (n : ℕ) :
    heatPaidSq (-x) n = heatPaidSq x n := by
  unfold heatPaidSq
  conv_rhs => rw [← heatRow_reflect]
  refine heatRow_congr fun u v hn => ?_
  rw [heatStop_neg _ _ _ _ hn, heatPay_reflect _ u v, neg_sq]

theorem heatWork_neg (x : ℝ) : heatWork (-x) = heatWork x := by
  simp only [heatWork, heatExitProb_neg]

theorem heatSecond_neg (x : ℝ) : heatSecond (-x) = heatSecond x := by
  simp only [heatSecond, heatPaidSq_neg]

private theorem heat_work_error {x C : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (hc : 0 < C)
    (hb : ∀ n u v : ℕ, u+v=n+1 → 0 < heatStop x n u v →
      |((u:ℝ)-v) - (davisAlpha/davisBeta) * (2 * heatPay (n+1) u v)| * heatAbs u v ≤
        C * √(n+1:ℝ)) :
    |heatWork x - davisAlpha / (davisBeta*x)| ≤ C * 32 * exp 55 * log (2/x) := by
  let a := davisAlpha/davisBeta
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have he (n : ℕ) :
      |heatDisplacement x n - a * (2 * heatPaid x n)| ≤
        (heatExitProb x n * √(n+1:ℝ)) * (x*C) := by
    let F (u v : ℕ) := ((u:ℝ)-v) - a * (2 * heatPay (n+1) u v)
    have hodd : ∀ u v, F v u = -F u v := by
      intro u v
      unfold F
      rw [heatPay_reflect _ u v]
      ring
    have hr := heat_reflected_error h0.le hx n F hodd (hb n)
    have heq : heatRow (n+1) (fun u v => heatStop x n u v * F u v) =
        heatDisplacement x n - a * (2 * heatPaid x n) := by
      rw [heatDisplacement, heatPaid, mul_comm 2, ← heatRow_mul, mul_comm a, ← heatRow_mul,
        ← heatRow_sub]
      refine heatRow_congr fun u v _ => ?_
      unfold F
      ring
    exact (congrArg abs heq.symm).trans_le (hr.trans_eq (by ring))
  have hs (N : ℕ) :
      |(∑ i ∈ Finset.range N, heatDisplacement x i) - a *
        (2 * ∑ i ∈ Finset.range N, heatPaid x i)| ≤
      (32*exp 55*log (2/x))*(x*C) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (heat_sqrt_work h0 hx N) (by positivity)
  have hc' := (heat_calibration hx' h0.ne').tendsto_sum_nat
  rw [ite_eq_left h0] at hc'
  have hl := ((heat_wald hx' h0.ne').sub ((hc'.const_mul 2).const_mul a)).abs
  have hh := le_of_tendsto hl (Eventually.of_forall hs)
  have heq : |heatWork x - davisAlpha/(davisBeta*x)| * x =
      |heatWork x*x-a*(2*(1/2))| := by
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
    congr 1
    unfold a
    field_simp
  apply le_of_mul_le_mul_right _ h0
  rw [heq]
  exact hh.trans_eq (by ring)

private theorem heat_second_error {x C : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (hc : 0 < C)
    (hb : ∀ n u v : ℕ, u+v=n+1 → 0 < heatStop x n u v →
      |4 * (heatPay (n+1) u v)^2 - davisBeta^2 * (n+1:ℝ)| ≤ C * √(n+1:ℝ)) :
    |4*heatSecond x - davisBeta^2*heatWork x| ≤ C * 32 * exp 55 * log (2/x) := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have he (n : ℕ) :
      |4*heatPaidSq x n - davisBeta^2*(heatExitProb x n*(n+1:ℝ))| ≤
        heatExitProb x n * √(n+1:ℝ) * C := by
    rw [heatPaidSq, heatExitProb, mul_comm 4, mul_comm (davisBeta^2), ← heatRow_mul,
      ← heatRow_mul, ← heatRow_mul, ← heatRow_mul, ← heatRow_mul, ← heatRow_sub]
    refine heatRow_abs_le fun u v hn => ?_
    have hp := heatStop_nonneg hx' _ _ _ hn
    rcases hp.eq_or_lt with hz | hp'
    · simp [← hz]
    have hm := mul_le_mul_of_nonneg_left (hb n u v hn hp') hp
    rw [← abs_of_nonneg hp, ← abs_mul, abs_of_nonneg hp] at hm
    convert hm using 1
    · congr 1; ring
    · ring
  have hs (N : ℕ) :
      |4*(∑ i ∈ Finset.range N, heatPaidSq x i) -
        davisBeta^2*(∑ i ∈ Finset.range N, heatExitProb x i * (i+1:ℝ))| ≤
        C * 32 * exp 55 * log (2/x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (heat_sqrt_work h0 hx N) hc.le).trans_eq (by ring)
  have hv := (heatSecond_hasSum hx' h0.ne').tendsto_sum_nat
  have hw := (heatWork_hasSum hx' h0.ne').tendsto_sum_nat
  exact le_of_tendsto (((hv.const_mul 4).sub (hw.const_mul (davisBeta^2))).abs)
    (Eventually.of_forall hs)

/-- Uniform, non-asymptotic form of the small-drift moment estimates. -/
theorem heat_moments :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      |heatWork x - davisAlpha/(davisBeta*x)| ≤ K * log (2/x) ∧
      |heatSecond x - davisAlpha*davisBeta/(4*x)| ≤ K * log (2/x) := by
  obtain ⟨C,hc,h⟩ := heat_moment_bounds
  have hb := davisBeta_pos
  refine ⟨(1+davisBeta^2) * (C * 32 * exp 55), by positivity, ?_⟩
  intro x h0 hx
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have hw := heat_work_error h0 hx hc (fun n u v hn hp => (h x hx' n u v hn hp).1)
  have hv := heat_second_error h0 hx hc (fun n u v hn hp => (h x hx' n u v hn hp).2)
  have he := mul_le_mul_of_nonneg_left hw (sq_nonneg davisBeta)
  have hl := Real.log_nonneg (show 1 ≤ 2/x by rw [le_div_iff₀ h0]; linarith)
  have hp := mul_nonneg (show 0 ≤ C*32*exp 55 by positivity) hl
  have hp' := mul_nonneg (sq_nonneg davisBeta) hp
  constructor
  · linarith only [hw,hp']
  have hf : heatSecond x - davisAlpha*davisBeta/(4*x) =
      ((4*heatSecond x - davisBeta^2*heatWork x) +
        davisBeta^2 * (heatWork x - davisAlpha/(davisBeta*x)))/4 := by
    field_simp
    ring
  rw [hf, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply le_trans (div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num))
  rw [abs_mul, abs_of_nonneg (sq_nonneg davisBeta)]
  linarith only [hv,he,hp,hp']

end ThresholdHC.SharpConstants
end

/-! # Higher capped moments and signed bias

Two caps on the same stopping rule control the second work moment
without summing a separate tail estimate. The fourth score moment is
dominated by the second work moment at the same cap. -/

noncomputable section
open Real

namespace ThresholdHC.SharpConstants

def heatCappedMean (x : ℝ) (N : ℕ) := ∑ n ∈ Finset.range N, heatPaid x n

def heatCappedWorkSq (x : ℝ) (N : ℕ) :=
  (∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ)^2) + heatRow N (heatLive x N) * (N:ℝ)^2

def heatCappedFourth (x : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, heatRow (n+1) (fun u v => heatStop x n u v * (heatPay (n+1) u v)^4)

@[fun_prop] theorem continuous_heatCappedMean (N : ℕ) :
    Continuous (fun x => heatCappedMean x N) := by
  unfold heatCappedMean heatPaid heatRow
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u hu => ?_
  simp only [Finset.mem_range] at hu
  simp_rw [heatStop, heatIncoming_eq _ _ _ _ (show u+(n+1-u)=n+1 by omega), heatLike]
  fun_prop

@[fun_prop] theorem continuous_heatCappedWorkSq (N : ℕ) :
    Continuous (fun x => heatCappedWorkSq x N) := by
  unfold heatCappedWorkSq heatExitProb heatRow
  apply Continuous.add
  · refine continuous_finsetSum _ fun n _ => Continuous.mul ?_ continuous_const
    refine continuous_finsetSum _ fun u hu => ?_
    simp only [Finset.mem_range] at hu
    simp_rw [heatStop, heatIncoming_eq _ _ _ _ (show u+(n+1-u)=n+1 by omega), heatLike]
    fun_prop
  · refine Continuous.mul (continuous_finsetSum _ fun u hu => ?_) continuous_const
    simp only [Finset.mem_range] at hu
    simp_rw [heatLive_eq _ _ _ _ (show u+(N-u)=N by omega), heatLike]
    fun_prop

@[fun_prop] theorem continuous_heatCappedFourth (N : ℕ) :
    Continuous (fun x => heatCappedFourth x N) := by
  unfold heatCappedFourth heatRow
  refine continuous_finsetSum _ fun n _ => continuous_finsetSum _ fun u hu => ?_
  simp only [Finset.mem_range] at hu
  simp_rw [heatStop, heatIncoming_eq _ _ _ _ (show u+(n+1-u)=n+1 by omega), heatLike]
  fun_prop

theorem heatCappedMean_neg (x : ℝ) (N : ℕ) :
    heatCappedMean (-x) N = -heatCappedMean x N := by
  unfold heatCappedMean heatPaid
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← heatRow_reflect]
  unfold heatRow
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_range] at hu
  dsimp only
  rw [heatStop_neg _ _ _ _ (by omega), heatPay_reflect _ u (n+1-u), mul_neg, neg_neg]

theorem heatCappedMean_bias {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (N : ℕ) :
    |heatCappedMean x N - 1/2| ≤ (1 + 4*exp 55) * exp (-((x * √(N:ℝ))^2)/8) := by
  have h := heat_bias (show |x| ≤ 1 by rwa [abs_of_pos h0]) h0.ne' N
  rw [ite_eq_left h0, ← Real.exp_nat_mul] at h
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), show -(x^2*(N:ℝ))/8=N*(-(x^2)/8) by ring]
  exact h

theorem heatCappedWork_two_caps (x : ℝ) {m N : ℕ} (hm : m ≤ N) :
    heatCappedWork x m = (∑ n ∈ Finset.range N, heatExitProb x n * min (n+1:ℝ) (m:ℝ)) +
      heatRow N (heatLive x N) * m := by
  induction N, hm using Nat.le_induction with
  | base =>
    rw [heatCappedWork_eq]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [min_eq_left (show (n+1:ℝ) ≤ m by exact_mod_cast Finset.mem_range.mp hn)]
  | succ N h ih =>
    rw [ih, Finset.sum_range_succ,
      min_eq_right (show (m:ℝ) ≤ N+1 by exact_mod_cast (show m ≤ N+1 by omega)),
      ← heatRow_stop_add_live x N, add_mul, ← add_assoc]
    rfl

private theorem heat_work_sq_aux {N m d : ℝ} (hd : 0 ≤ d) (hn : d ≤ N) :
    d^2 ≤ m*d + N*(d-min d m) := by
  rcases le_total d m with h | h
  · rw [min_eq_left h]
    nlinarith
  rw [min_eq_right h]
  nlinarith

theorem heatCappedWorkSq_le {x : ℝ} (hx : |x| ≤ 1) {m N : ℕ} (hm : m ≤ N) :
    heatCappedWorkSq x N ≤ m * heatCappedWork x N +
      N * (heatCappedWork x N - heatCappedWork x m) := by
  have hs : (∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ)^2) ≤
      m * (∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ)) +
      N * ((∑ n ∈ Finset.range N, heatExitProb x n * (n+1:ℝ)) -
        ∑ n ∈ Finset.range N, heatExitProb x n * min (n+1:ℝ) (m:ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have h := heat_work_sq_aux (m := (m:ℝ)) (show (0:ℝ) ≤ n+1 by positivity)
      (show (n+1:ℝ) ≤ N by exact_mod_cast Finset.mem_range.mp hn)
    exact (mul_le_mul_of_nonneg_left h (heatExitProb_nonneg hx n)).trans_eq (by ring)
  rw [heatCappedWorkSq, heatCappedWork_two_caps x hm, heatCappedWork_eq x N]
  linarith only [hs]

theorem heatCappedFourth_bounds {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    0 ≤ heatCappedFourth x N ∧ heatCappedFourth x N ≤ heatCappedWorkSq x N := by
  unfold heatCappedFourth
  constructor
  · refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun u hu =>
      mul_nonneg (heatStop_nonneg hx _ _ _ ?_) (by positivity)
    simp only [Finset.mem_range] at hu
    omega
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (heatSurvival_nonneg hx N) (sq_nonneg _)))
  refine Finset.sum_le_sum fun n _ => ?_
  rw [heatExitProb, ← heatRow_mul]
  refine heatRow_le fun u v hn => mul_le_mul_of_nonneg_left ?_ (heatStop_nonneg hx _ _ _ hn)
  have h := pow_le_pow_left₀ (abs_nonneg _) (heatPay_bound (n+1) u v) 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by positivity)] at h
  push_cast at h
  rw [show 4=2*2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) _

theorem heatCappedWorkSq_neg (x : ℝ) (N : ℕ) :
    heatCappedWorkSq (-x) N = heatCappedWorkSq x N := by
  have he : heatRow N (heatLive (-x) N) = heatRow N (heatLive x N) := by
    conv_rhs => rw [← heatRow_reflect]
    refine heatRow_congr fun u v hn => ?_
    rw [heatLive_eq _ _ _ _ hn, heatLive_eq _ _ _ _ (by omega), heatAbs_symm v u]
    simp only [heatLike, sub_neg_eq_add, ← sub_eq_add_neg]
    ring
  simp only [heatCappedWorkSq, heatExitProb_neg, he]

theorem heatCappedFourth_neg (x : ℝ) (N : ℕ) :
    heatCappedFourth (-x) N = heatCappedFourth x N := by
  unfold heatCappedFourth
  refine Finset.sum_congr rfl fun n _ => ?_
  conv_rhs => rw [← heatRow_reflect]
  refine heatRow_congr fun u v hn => ?_
  rw [heatStop_neg _ _ _ _ hn, heatPay_reflect _ u v]
  ring

end ThresholdHC.SharpConstants
end
