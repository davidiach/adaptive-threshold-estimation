import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic
import ThresholdHC.SharpConstants.BalanceWalk
import ThresholdHC.SharpConstants.Inspection

/-!
# The third score on the stopped balance walk

The signed drift is x = 2p - 1. In the payment and the two polynomial
corrections, n denotes the number of flips and s is the signed balance.
The value assigned at s = 0 is immaterial because ties have zero exit mass.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

def thirdP (n s : ℝ) :=
  let t := s^2/n
  3 + 12*t - t^2 + (1/n)*(2-(2+1/(n+1))*t)

def thirdZ (n s : ℝ) := n*thirdP n s/(40*s)

def thirdH (n s : ℝ) := s^3/(n+1)

/-- The even correction with 25 times the quadratic correction added.
Combining them eliminates the second moment of s²/n from the proof. -/
def thirdF (n s : ℝ) :=
  s^6/(n+1)^2 - 14*s^4/(n+1) - 8*s^4/(n+1)^2 + 10*s^2/(n+1) + 25*s^2

def thirdPred (n s : ℝ) (f : ℝ → ℝ) :=
  ((n+s)^2*f (s-1)+(n-s)^2*f (s+1))/(2*n^2)

def thirdRow (x : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ range (n+1), balLive x n k * f (balS n k)

def thirdOut (x : ℝ) (n : ℕ) (f : ℝ → ℝ) :=
  ∑ k ∈ range (n+2), balStop x n k * f (balS (n+1) k)

def thirdPay (x : ℝ) (n : ℕ) := thirdOut x n (thirdZ (n+1:ℝ))
def thirdSq (x : ℝ) (n : ℕ) := thirdOut x n (fun s => thirdZ (n+1:ℝ) s ^ 2)
def thirdWork (x : ℝ) (n : ℕ) := thirdOut x n (fun _ => (n+1:ℝ))

theorem balS_abs_le (n k : ℕ) (hk : k ≤ n) : |balS n k| ≤ n := by
  have he : (k : ℝ) ≤ n := by exact_mod_cast hk
  rw [balS,abs_le]
  constructor <;> linarith

@[simp] theorem thirdRow_zero (x : ℝ) (f : ℝ → ℝ) :
    thirdRow x 0 f = f 0 := by simp [thirdRow,balS,balLive]

theorem thirdSq_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : 0 ≤ thirdSq x n := by
  unfold thirdSq thirdOut
  refine sum_nonneg fun k _ => mul_nonneg (balStop_nonneg hx n k) (sq_nonneg _)

theorem thirdWork_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : 0 ≤ thirdWork x n := by
  unfold thirdWork thirdOut
  refine sum_nonneg fun k _ => mul_nonneg (balStop_nonneg hx n k) (by positivity)

end ThresholdHC.SharpConstants
end

/-!
# Weighted tails of balance survival

Keeping the first two weights exact before telescoping improves the
harmonic bound to 23/16. The squared weights need only monotonicity of
survival after the first flip.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

variable {x : ℝ} (hx : |x| ≤ 1)
include hx

private theorem thirdWeight_step (n : ℕ) :
    balG x (n+2)/(n+2:ℝ) ≤ 2*(balG x (n+1)-balG x (n+2)) := by
  rw [div_le_iff₀ (by positivity)]
  have he : 0 ≤ (n+1:ℝ)*(x/2)^2*balG x n :=
    mul_nonneg (by positivity) (balG_nonneg hx _)
  linarith only [balG_recurrence x n, balG_decreasing hx (n+1), he]

theorem thirdWeight_bound (N : ℕ) :
    (∑ n ∈ range N, balG x (n+1)/(n+1:ℝ)) ≤ 23/16 := by
  have h (m : ℕ) :
      (∑ n ∈ range (m+2), balG x (n+1)/(n+1:ℝ)) + 2*balG x (m+2) ≤ 23/16 := by
    induction m with
    | zero =>
      have he := balG_recurrence x 0
      norm_num [Finset.sum_range_succ] at he ⊢
      linarith [sq_nonneg x]
    | succ m ih =>
      rw [show m+1+2=m+2+1 by omega, Finset.sum_range_succ, Nat.cast_add, Nat.cast_ofNat]
      have hh := thirdWeight_step hx (m+1)
      rw [Nat.cast_add, Nat.cast_one, show m+1+1=m+2 by omega, show m+1+2=m+2+1 by omega,
        show (m:ℝ)+1+2=m+2+1 by ring] at hh
      linarith only [hh, ih]
  match N with
  | 0 => norm_num
  | 1 => norm_num
  | m+2 => linarith only [h m, balG_nonneg hx (m+2)]

theorem thirdWeightSq_bound (N : ℕ) :
    (∑ n ∈ range N, balG x (n+1)/(n+1:ℝ)^2) ≤ 1 := by
  have hu (m : ℕ) : balG x (m+1) ≤ 1/2 := by
    induction m with
    | zero => simp
    | succ m ih => exact (balG_decreasing hx (m+1)).trans ih
  have h (m : ℕ) :
      (∑ n ∈ range (m+1), balG x (n+1)/(n+1:ℝ)^2) + (1/2)/(m+1:ℝ) ≤ 1 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hh : balG x (m+1+1)/(m+1+1:ℝ)^2 + (1/2)/(m+1+1:ℝ) ≤ (1/2)/(m+1:ℝ) := by
        refine (add_le_add_left
          (div_le_div_of_nonneg_right (hu (m+1)) (sq_nonneg _)) _).trans ?_
        field_simp
        linarith
      linarith only [hh, ih]
  cases N with
  | zero => simp
  | succ m => exact (le_add_of_nonneg_right (by positivity)).trans (h m)

end ThresholdHC.SharpConstants
end

/-! # Finite telescoping identities for the third score -/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

/-- Summing the reverse transition over arrivals recovers exactly the old
live row. No bound on the test function is needed at any finite depth. -/
theorem thirdRow_pred (x : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    thirdRow x (n+1) (fun s => thirdPred (n+1:ℝ) s f) = thirdRow x n f := by
  let A (k : ℕ) := (f (balS (n+1) k-1)+f (balS (n+1) k+1))/2
  let B (k : ℕ) := (f (balS (n+1) k-1)-f (balS (n+1) k+1))/(n+1:ℝ)
  have he : thirdRow x (n+1) (fun s => thirdPred (n+1:ℝ) s f) =
      (∑ k ∈ range (n+2), balArrive x n k*A k) +
      (∑ k ∈ range (n+2), balLive x (n+1) k*(2*k-(n+1):ℝ)*B k) := by
    rw [← sum_add_distrib,thirdRow]
    refine sum_congr rfl fun k hk => ?_
    rw [balArrive_eq _ _ _ (by have := mem_range.mp hk; omega)]
    simp only [A,B,thirdPred,balS,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [he,balArrive_sum,balLive_signed,mul_sum,← sum_add_distrib,thirdRow]
  refine sum_congr rfl fun k _ => ?_
  simp only [A,B,balS_succ,add_sub_cancel_right]
  simp only [balS_pred,sub_add_cancel]
  field_simp
  ring

theorem thirdOut_mass (x : ℝ) (n : ℕ) :
    thirdOut x n (fun _ => 1) = balG x n - balG x (n+1) := by
  rw [thirdOut,← balArrive_total x n,balG,← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_one,← balStop_add_live _ _ _ (by have := mem_range.mp hk; omega),add_sub_cancel_right]

theorem thirdWork_eq (x : ℝ) (n : ℕ) :
    thirdWork x n = (n+1:ℝ)*(balG x n - balG x (n+1)) := by
  rw [← thirdOut_mass,thirdWork]
  simp only [thirdOut,sum_mul,mul_one,mul_comm (n+1:ℝ)]

theorem thirdOut_first (x : ℝ) (n : ℕ) :
    thirdOut x n id + thirdRow x (n+1) id = thirdRow x n id + x * balG x n := by
  simp only [thirdOut,thirdRow,id_eq]
  rw [← sum_add_distrib]
  have he : (∑ k ∈ range (n+2), (balStop x n k * balS (n+1) k +
      balLive x (n+1) k * balS (n+1) k)) =
      ∑ k ∈ range (n+2), balArrive x n k * balS (n+1) k := by
    refine sum_congr rfl fun k hk => ?_
    rw [← add_mul,balStop_add_live _ _ _ (by have := mem_range.mp hk; omega)]
  rw [he,balArrive_sum,balG,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [balS_succ,balS_pred]
  ring

theorem third_mean_identity {m : ℝ} (hm : 0 < m) (s : ℝ) :
    s^2/m^2*(40*thirdZ m s) =
      6*(s/m) + 7*(s^2/m^2)*s + thirdH m s - thirdPred m s (thirdH (m-1)) := by
  by_cases hs : s = 0
  · subst s; simp [thirdPred,thirdH]; ring_nf; simp
  simp only [thirdZ,thirdP,thirdPred,thirdH,sub_add_cancel]
  field_simp
  ring

theorem thirdPay_step (x : ℝ) (n : ℕ) :
    40*thirdPay x n = 10*x*balG x n +
      7*thirdRow x n id - 7*thirdRow x (n+1) id +
      thirdRow x (n+1) (thirdH (n+1:ℝ)) - thirdRow x n (thirdH n) := by
  have he : 40*thirdPay x n =
      6/(n+1:ℝ) * (∑ k ∈ range (n+2), balLive x (n+1) k * (2*k-(n+1):ℝ)) +
      7*thirdOut x n id + thirdRow x (n+1) (thirdH (n+1:ℝ)) - thirdRow x n (thirdH n) := by
    rw [← thirdRow_pred x n (thirdH n)]
    unfold thirdPay thirdOut thirdRow
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h := third_mean_identity (by positivity : 0 < (n+1:ℝ)) (balS (n+1) k)
    rw [add_sub_cancel_right] at h
    simp only [balStop,id_eq,balS,Nat.cast_add,Nat.cast_one] at h ⊢
    linear_combination balLive x (n+1) k * h
  rw [balLive_moment] at he
  have hd : 6/(n+1:ℝ)*((n+1:ℝ)*x/2*balG x n) = 3*x*balG x n := by field_simp; ring
  rw [hd] at he
  linarith only [he,thirdOut_first x n]

theorem thirdPay_partial (x : ℝ) (N : ℕ) :
    40*(∑ n ∈ range N, thirdPay x n) =
      10*x*(∑ n ∈ range N, balG x n) - 7*thirdRow x N id + thirdRow x N (thirdH N) := by
  induction N with
  | zero => simp [thirdH]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [ih,thirdPay_step x n]

theorem thirdWork_partial (x : ℝ) (N : ℕ) :
    (∑ n ∈ range N, thirdWork x n) = (∑ n ∈ range N, balG x n) - N*balG x N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_add,Nat.cast_one,ih,thirdWork_eq]
    ring

end ThresholdHC.SharpConstants
end

/-!
# Vanishing polynomial corrections for the third score

At nonzero drift the probability of a live coin decays exponentially.
The bound on the signed balance by the depth then suffices for every
polynomial in the correction terms.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Finset Filter
open scoped Topology

variable {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0)
include hx h0

private theorem third_poly_tail (p : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^p * balG x n) atTop (𝓝 0) := by
  have he : exp (-(x^2)/8) < 1 := exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero h0)) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_const_mul_const_pow_of_lt_one p (exp_pos _).le he)
    (fun n => mul_nonneg (by positivity) (balG_nonneg hx n)) ?_
  intro n
  exact mul_le_mul_of_nonneg_left ((balG_tail hx n).trans
    (div_le_self (by positivity) (one_le_sqrt.mpr (by simp)))) (by positivity)

private theorem third_row_tail (f : ℕ → ℝ → ℝ) (p : ℕ) (a : ℝ)
    (hb : ∀ (n : ℕ), 1 ≤ n → ∀ s : ℝ, |s| ≤ n → |f n s| ≤ a * (n:ℝ)^p) :
    Tendsto (fun n : ℕ => thirdRow x n (f n)) atTop (𝓝 0) := by
  have hu := (third_poly_tail hx h0 p).const_mul a
  rw [mul_zero] at hu
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply, thirdRow, balG]
  rw [← mul_assoc, mul_comm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, abs_of_nonneg (balLive_nonneg hx _ _)]
  exact mul_le_mul_of_nonneg_left
    (hb n hn _ (balS_abs_le n k (by have := mem_range.mp hk; omega))) (balLive_nonneg hx _ _)

theorem thirdG_limit : Tendsto (fun n : ℕ => (n:ℝ) * balG x n) atTop (𝓝 0) := by
  simpa only [pow_one] using third_poly_tail hx h0 1

theorem thirdRowS_limit : Tendsto (fun n : ℕ => thirdRow x n id) atTop (𝓝 0) := by
  refine third_row_tail hx h0 (fun _ => id) 1 1 ?_
  intro n _ s hs
  simpa only [id_eq, one_mul, pow_one] using hs

theorem thirdRowH_limit :
    Tendsto (fun n : ℕ => thirdRow x n (thirdH n)) atTop (𝓝 0) := by
  refine third_row_tail hx h0 (fun n => thirdH n) 3 1 ?_
  intro n _ s hs
  rw [thirdH, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1), abs_pow, one_mul]
  exact (div_le_self (by positivity) (by simp)).trans
    (pow_le_pow_left₀ (abs_nonneg _) hs _)

theorem thirdRowF_limit :
    Tendsto (fun n : ℕ => thirdRow x n (thirdF n)) atTop (𝓝 0) := by
  refine third_row_tail hx h0 (fun n => thirdF n) 6 58 ?_
  intro n hn s hs
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hpow (p : ℕ) (hp : p ≤ 6) : |s|^p ≤ (n:ℝ)^6 :=
    (pow_le_pow_left₀ (abs_nonneg _) hs p).trans (pow_le_pow_right₀ hn' hp)
  have h₁ : 1 ≤ (n:ℝ)+1 := by simp
  have h₂ : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ h₁
  unfold thirdF
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  apply (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans
  apply (add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _).trans
  simp only [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < (n:ℝ)+1),
    abs_of_pos (by norm_num : (0:ℝ)<14), abs_of_pos (by norm_num : (0:ℝ)<8),
    abs_of_pos (by norm_num : (0:ℝ)<10), abs_of_pos (by norm_num : (0:ℝ)<25)]
  linarith only [div_le_self (show 0 ≤ |s|^6 by positivity) h₂,
    div_le_self (show 0 ≤ 14*|s|^4 by positivity) h₁,
    div_le_self (show 0 ≤ 8*|s|^4 by positivity) h₂,
    div_le_self (show 0 ≤ 10*|s|^2 by positivity) h₁,
    hpow 6 le_rfl, hpow 4 (by decide), hpow 2 (by decide)]

end ThresholdHC.SharpConstants
end

/-!
# Pointwise second moment for the third score

The even correction cancels the leading powers of the squared balance.
After clearing the denominator the remaining quadratic is positive from
depth three onwards by completing a square. The first row contributes a
strict improvement, retained explicitly in the bound.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

private theorem third_tie_bound {n : ℝ} (hn : 0 < n) (s : ℝ) :
    s^2/n^2 * (1600*(thirdZ n s)^2) ≤ (thirdP n s)^2 := by
  by_cases hs : s = 0
  · rw [hs, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, zero_mul]
    exact sq_nonneg _
  unfold thirdZ
  exact le_of_eq (by field_simp; ring)

set_option maxHeartbeats 800000 in
private theorem third_second_exact {n : ℝ} (hn : 0 < n) (s : ℝ) :
    let t := s^2/n
    (thirdP n s)^2 + thirdF n s - thirdPred n s (thirdF (n-1)) =
      -16 + 256*(s^2/n) - 38*(s^2/n^2) + 16/n + 11/n^2 -
      t*((52*n^2+53*n-7)*(n+1) - n*(3*n^2+52*n+42)*t + n^2*(2*n+1)*t^2) /
        (n^3*(n+1)^2) := by
  simp only [thirdP, thirdF, thirdPred, sub_add_cancel]
  field_simp
  ring

private theorem third_quadratic_nonneg {n t : ℝ} (hn : 3 ≤ n) (ht : 0 ≤ t) :
    0 ≤ (52*n^2+53*n-7)*(n+1) - n*(3*n^2+52*n+42)*t + n^2*(2*n+1)*t^2 := by
  have hp : 0 < n := by linarith
  have hA : 49*n*(n+1) ≤ 52*n^2+53*n-7 := by nlinarith
  have hB : 3*n^2+52*n+42 ≤ 15*(n+1)^2 := by nlinarith
  have hC : (5/4)*(n+1)^2 ≤ n*(2*n+1) := by nlinarith
  have hQ : 0 ≤ 49-15*t+(5/4)*t^2 := by nlinarith [sq_nonneg (t-6)]
  linarith only [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ n+1),
    mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ n*t),
    mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n*t^2),
    mul_nonneg (by positivity : 0 ≤ n*(n+1)^2) hQ]

theorem third_second_le {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : |s| ≤ (n:ℝ))
    (hs1 : n = 1 → s^2 = 1) :
    s^2/(n:ℝ)^2 * (1600*(thirdZ n s)^2) + thirdF n s -
      thirdPred n s (thirdF ((n:ℝ)-1)) ≤
      -16 + 256*(s^2/(n:ℝ)) - 38*(s^2/(n:ℝ)^2) + 16/(n:ℝ) + 11/(n:ℝ)^2 -
        (if n=1 then 51/2 else 0) := by
  have hp : (0:ℝ) < n := by positivity
  refine (sub_le_sub (add_le_add_left (third_tie_bound hp s) _) le_rfl).trans ?_
  rw [third_second_exact hp]
  by_cases h : n = 1
  · have hh := hs1 h
    norm_num [h,hh]
  rw [ite_eq_right h]
  refine sub_le_sub le_rfl ?_
  have ht : 0 ≤ s^2/(n:ℝ) := by positivity
  refine div_nonneg (mul_nonneg ht ?_) (by positivity)
  by_cases h₂ : n = 2
  · subst n
    norm_num at hs ⊢
    have hh := (sq_le_sq.mpr (show |s| ≤ |(2:ℝ)| by simpa using hs))
    nlinarith only [hh,sq_nonneg (s^2)]
  exact third_quadratic_nonneg (by exact_mod_cast (show 3 ≤ n by omega)) ht

end ThresholdHC.SharpConstants
end

/-!
# Sharp uniform upper bound for the third score

The even correction telescopes. Keeping the first two harmonic terms
exact gives a rational proof of the required numerical slack, without
an evaluation of the logarithmic series.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset Filter
open scoped Topology

variable {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0)

include hx in
private theorem thirdSq_step (n : ℕ) :
    1600*thirdSq x n + thirdRow x (n+1) (thirdF (n+1:ℝ)) - thirdRow x n (thirdF n) ≤
      -16*balG x (n+1) + 256*thirdWork x n - 38*thirdOut x n (fun _ => 1) +
      16*(balG x (n+1)/(n+1:ℝ)) + 11*(balG x (n+1)/(n+1:ℝ)^2) -
      (if n+1=1 then 51/2 else 0)*balG x (n+1) := by
  rw [← thirdRow_pred x n (thirdF n)]
  simp only [thirdSq,thirdWork,thirdOut,thirdRow,balG,div_eq_mul_inv,
    sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ n+1 := by have := mem_range.mp hk; omega
  have he : n+1 = 1 → (balS (n+1) k)^2 = 1 := by
    intro h
    rw [h] at hk' ⊢
    interval_cases k <;> norm_num [balS]
  have hi := third_second_le (Nat.succ_pos n) _ (balS_abs_le _ _ hk') he
  rw [Nat.cast_succ,add_sub_cancel_right] at hi
  have hw : balStop x n k * (n+1:ℝ) =
      balLive x (n+1) k * (balS (n+1) k ^ 2 / (n+1:ℝ)) := by
    unfold balStop
    field_simp
  rw [hw]
  simp only [balStop,Nat.succ_eq_add_one,div_eq_mul_inv] at hi ⊢
  linear_combination mul_le_mul_of_nonneg_left hi (balLive_nonneg hx (n+1) k)

include hx in
theorem thirdSq_partial (N : ℕ) :
    1600*(∑ n ∈ range N, thirdSq x n) + thirdRow x N (thirdF N) ≤
      240*(∑ n ∈ range N, balG x n) - 256*N*balG x N - 22 + 22*balG x N +
      16*(∑ n ∈ range N, balG x (n+1)/(n+1:ℝ)) +
      11*(∑ n ∈ range N, balG x (n+1)/(n+1:ℝ)^2) -
      (if N=0 then 0 else 51/4) := by
  induction N with
  | zero => norm_num [thirdF]
  | succ n ih =>
    have h := thirdSq_step hx n
    rw [thirdWork_eq,thirdOut_mass] at h
    simp only [sum_range_succ,Nat.cast_add,Nat.cast_one,Nat.succ_ne_zero,↓reduceIte]
    by_cases hn : n=0
    · subst n
      norm_num [thirdF] at h ih ⊢
      linarith only [h,ih]
    · rw [ite_eq_right hn] at ih
      rw [ite_eq_right (by omega : n+1 ≠ 1)] at h
      linarith only [h,ih]

include hx h0

theorem thirdG_hasSum : HasSum (balG x) (2/|x|) := by
  have h := balG_hasSum (abs_pos.mpr h0) hx
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp] at h ⊢; exact h
  · simpa only [abs_of_nonpos hn,show balG (-x) = balG x from funext (balG_neg x)] using h

/-- Uniform in the truncation level. We compare to any later row
before taking the limit, so no sign condition on the potential is needed. -/
theorem thirdSq_bound (N : ℕ) :
    (∑ n ∈ range N, thirdSq x n) ≤ 3/20 * (2/|x|) := by
  have hg := thirdG_hasSum hx h0
  have h : Tendsto (fun n : ℕ =>
        240*(∑ i ∈ range n, balG x i) + 22*balG x n - thirdRow x n (thirdF n))
      atTop (𝓝 (240*(2/|x|))) := by
    simpa only [mul_zero,add_zero,sub_zero] using
      ((hg.tendsto_sum_nat.const_mul 240).add
        (hg.summable.tendsto_atTop_zero.const_mul 22)).sub (thirdRowF_limit hx h0)
  have he : 1600*(∑ i ∈ range N, thirdSq x i) ≤ 240*(2/|x|) := by
    apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hn'
    have h₁ := thirdSq_partial hx n
    rw [ite_eq_right hn'.ne'] at h₁
    have h₂ : (∑ i ∈ range N, thirdSq x i) ≤ ∑ i ∈ range n, thirdSq x i :=
      sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun i _ _ => thirdSq_nonneg hx i)
    linarith only [h₁,h₂,thirdWeight_bound hx n,thirdWeightSq_bound hx n,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (balG_nonneg hx n)]
  linarith only [he]

theorem thirdSq_summable : Summable (thirdSq x) :=
  summable_of_sum_range_le (thirdSq_nonneg hx) (thirdSq_bound hx h0)

theorem thirdWork_limit :
    Tendsto (fun N => ∑ n ∈ range N, thirdWork x n) atTop (𝓝 (2/|x|)) := by
  simp_rw [thirdWork_partial]
  simpa only [sub_zero] using (thirdG_hasSum hx h0).tendsto_sum_nat.sub (thirdG_limit hx h0)

theorem thirdPay_limit :
    Tendsto (fun N => ∑ n ∈ range N, thirdPay x n) atTop (𝓝 (x/|x|/2)) := by
  have ht := ((((thirdG_hasSum hx h0).tendsto_sum_nat.const_mul (10*x)).sub
    ((thirdRowS_limit hx h0).const_mul 7)).add (thirdRowH_limit hx h0)).div_const 40
  rw [show (10*x*(2/|x|)-7*0+0)/40 = x/|x|/2 by ring] at ht
  exact ht.congr (fun N => by rw [← thirdPay_partial]; ring)

theorem thirdMass_limit :
    Tendsto (fun N => ∑ n ∈ range N, thirdOut x n (fun _ => 1)) atTop (𝓝 1) := by
  simp_rw [thirdOut_mass]
  simp only [sum_range_sub',balG_zero]
  simpa only [sub_zero] using (thirdG_hasSum hx h0).summable.tendsto_atTop_zero.const_sub 1

end ThresholdHC.SharpConstants
end

/-!
# The cost and score law for the uncapped third-score walk

A layer is one finite row of natural exits. Integrating a test function
on the countable sum of layers agrees with summing the mixed, conditional
exit expectations over the possible durations.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap)
open scoped ENNReal

def thirdLayer (μ : Measure Gap) (q : Gap → ℝ) (n : ℕ) : Measure (ℝ × ℝ) :=
  ∑ k ∈ range (n+2), ENNReal.ofReal
    (∫ d, q d * balStop (2*d.val) n k + (1-q d) * balStop (-(2*d.val)) n k ∂μ) •
      Measure.dirac ((n:ℝ)+1,thirdZ (n+1:ℝ) (balS (n+1) k))

def thirdLaw (μ : Measure Gap) (q : Gap → ℝ) : Measure (ℝ × ℝ) :=
  Measure.sum (thirdLayer μ q)

def thirdTest (f : ℝ × ℝ → ℝ) (x : ℝ) (n : ℕ) :=
  thirdOut x n (fun s => f ((n:ℝ)+1,thirdZ (n+1:ℝ) s))

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

omit [IsProbabilityMeasure μ] in
private theorem thirdLayer_integrable (q : Gap → ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) :
    Integrable f (thirdLayer μ q n) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include hm hq
private theorem thirdLayer_weight (n k : ℕ) (hk : k ∈ range (n+2)) :
    Integrable (fun d => q d * balStop (2*d.val) n k + (1-q d) * balStop (-(2*d.val)) n k) μ ∧
    0 ≤ ∫ d, q d * balStop (2*d.val) n k + (1-q d) * balStop (-(2*d.val)) n k ∂μ := by
  let i : BalCallIndex (n+1) := .inl ⟨⟨n, Nat.lt_succ_self n⟩, ⟨k, mem_range.mp hk⟩⟩
  have he := balCallMix_range q hq (n+1) i
  exact ⟨Integrable.of_mem_Icc 0 1 (by unfold balStop balLive; fun_prop) (ae_of_all _ he),
    integral_nonneg (fun d => (he d).1)⟩

theorem thirdTest_integrable (f : ℝ × ℝ → ℝ) (n : ℕ) :
    Integrable (fun d => q d * thirdTest f (2*d.val) n + (1-q d) * thirdTest f (-(2*d.val)) n) μ := by
  simp only [thirdTest,thirdOut,Finset.mul_sum,← Finset.sum_add_distrib,← mul_assoc,← add_mul]
  exact integrable_finsetSum _ (fun k hk =>
    (thirdLayer_weight μ hm hq n k hk).1.mul_const _)

private theorem thirdLayer_integral (f : ℝ × ℝ → ℝ) (n : ℕ) :
    (∫ a, f a ∂thirdLayer μ q n) =
    ∫ d, q d * thirdTest f (2*d.val) n + (1-q d) * thirdTest f (-(2*d.val)) n ∂μ := by
  have hx := integrable_finsetSum_measure.mp (thirdLayer_integrable μ q f n)
  unfold thirdLayer
  rw [integral_finsetSum_measure hx]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul]
  simp only [thirdTest,thirdOut,Finset.mul_sum,← Finset.sum_add_distrib,← mul_assoc,← add_mul]
  rw [integral_finsetSum _ (fun k hk => (thirdLayer_weight μ hm hq n k hk).1.mul_const _)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [ENNReal.toReal_ofReal (thirdLayer_weight μ hm hq n k hk).2, integral_mul_const]

theorem thirdLaw_spec (f : ℝ × ℝ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    let B := fun n => ∫ d, q d * thirdTest f (2*d.val) n + (1-q d) * thirdTest f (-(2*d.val)) n ∂μ
    Summable B → Integrable f (thirdLaw μ q) := by
  intro B hB
  refine integrable_sum_measure (thirdLayer_integrable μ q f) ?_
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf _), thirdLayer_integral μ hm hq f]
  exact hB

theorem thirdLaw_integral (f : ℝ × ℝ → ℝ) (hi : Integrable f (thirdLaw μ q)) :
    HasSum (fun n => ∫ d, q d * thirdTest f (2*d.val) n + (1-q d) * thirdTest f (-(2*d.val)) n ∂μ)
      (∫ a, f a ∂thirdLaw μ q) := by
  have h := hasSum_integral_measure (μ := thirdLayer μ q) hi
  simp_rw [thirdLayer_integral μ hm hq f] at h
  exact h

end ThresholdHC.SharpConstants
end

/-!
# Mixing the third score over the population

The finite sums below are the contributions from coins which have stopped
by a given depth. Bounds on these sums control the countable exit law
without exchanging any conditionally convergent series.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

def thirdSum (f : ℝ × ℝ → ℝ) (x : ℝ) (N : ℕ) := ∑ n ∈ range N, thirdTest f x n

def thirdMixed (q : Gap → ℝ) (f : ℝ × ℝ → ℝ) (N : ℕ) (d : Gap) :=
  q d*thirdSum f (2*d.val) N + (1-q d)*thirdSum f (-(2*d.val)) N

def thirdLayerMean (μ : Measure Gap) (q : Gap → ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) :=
  ∫ d, q d * thirdTest f (2*d.val) n + (1-q d) * thirdTest f (-(2*d.val)) n ∂μ

theorem thirdGap (d : Gap) {x : ℝ} (hd : |x| = 2*d.val) :
    |x| ≤ 1 ∧ x ≠ 0 ∧ 2/|x| = (d:ℝ)⁻¹ := by
  have hp := d.property.1
  have hx : 0 < |x| := by linarith
  refine ⟨by linarith [d.property.2],abs_pos.mp hx,?_⟩
  rw [hd]
  field_simp

theorem thirdGap_sign (d : Gap) :
    |2*d.val| = 2*d.val ∧ |-(2*d.val)| = 2*d.val := by
  simp only [abs_neg,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) d.property.1),and_self]

theorem thirdSum_one (x : ℝ) (N : ℕ) :
    thirdSum (fun _ => 1) x N = 1 - balG x N := by
  change (∑ n ∈ range N, thirdOut x n (fun _ => 1)) = _
  simp_rw [thirdOut_mass]
  rw [sum_range_sub',balG_zero]

theorem thirdSum_work (x : ℝ) (N : ℕ) :
    thirdSum (fun a => |a.1|) x N = (∑ n ∈ range N, thirdWork x n) := by
  simp only [thirdSum,thirdTest,thirdWork,abs_of_pos ((show ∀ n : ℕ, 0 < (n:ℝ)+1 by
    intro n; positivity) _)]

theorem thirdSum_pay_bound {x : ℝ} (hx : |x| ≤ 1) (h0 : x ≠ 0) (N : ℕ) :
    |thirdSum (fun a => a.2) x N| ≤ 1 + 3/20 * (2/|x|) := by
  calc
    _ ≤ thirdSum (fun _ => 1) x N + ∑ n ∈ range N, thirdSq x n := by
      unfold thirdSum
      rw [← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
      unfold thirdTest thirdSq thirdOut
      rw [← sum_add_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul,abs_of_nonneg (balStop_nonneg hx _ _),← mul_add]
      apply mul_le_mul_of_nonneg_left _ (balStop_nonneg hx _ _)
      dsimp only
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (thirdZ (n+1:ℝ) (balS (n+1) k)+1/2)],
        by nlinarith [sq_nonneg (thirdZ (n+1:ℝ) (balS (n+1) k)-1/2)]⟩
    _ ≤ _ := add_le_add (by rw [thirdSum_one]; exact sub_le_self _ (balG_nonneg hx _))
      (thirdSq_bound hx h0 N)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq

theorem thirdMixed_integral (f : ℝ × ℝ → ℝ) (N : ℕ) :
    Integrable (thirdMixed q f N) μ ∧
    (∫ d, thirdMixed q f N d ∂μ) = ∑ n ∈ range N, thirdLayerMean μ q f n := by
  unfold thirdMixed thirdSum thirdLayerMean
  simp only [mul_sum,← sum_add_distrib]
  exact ⟨integrable_finsetSum _ (fun n _ => thirdTest_integrable μ hm hq f n),
    integral_finsetSum _ (fun n _ => thirdTest_integrable μ hm hq f n)⟩

theorem thirdLaw_nonneg_bound (f : ℝ × ℝ → ℝ) (hf : ∀ a, 0 ≤ f a)
    (C : Gap → ℝ) (hc : Integrable C μ)
    (hb : ∀ d : Gap, ∀ x : ℝ, |x| = 2*d.val → ∀ N, thirdSum f x N ≤ C d) :
    Integrable f (thirdLaw μ q) ∧ (∫ a, f a ∂thirdLaw μ q) ≤ ∫ d, C d ∂μ := by
  have hn (n) : 0 ≤ thirdLayerMean μ q f n := by
    refine integral_nonneg fun d => ?_
    have h (x : ℝ) (hd : |x| = 2*d.val) : 0 ≤ thirdTest f x n := by
      unfold thirdTest thirdOut
      exact sum_nonneg fun k _ => mul_nonneg (balStop_nonneg (thirdGap d hd).1 _ _) (hf _)
    exact add_nonneg (mul_nonneg (hq d).1 (h _ (thirdGap_sign d).1))
      (mul_nonneg (sub_nonneg.mpr (hq d).2) (h _ (thirdGap_sign d).2))
  have hu (N) : (∑ n ∈ range N, thirdLayerMean μ q f n) ≤ ∫ d, C d ∂μ := by
    obtain ⟨hi,he⟩ := thirdMixed_integral μ hm hq f N
    rw [← he]
    refine integral_mono hi hc fun d => ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb d _ (thirdGap_sign d).1 N) (hq d).1)
      (mul_le_mul_of_nonneg_left (hb d _ (thirdGap_sign d).2 N)
        (sub_nonneg.mpr (hq d).2))).trans_eq (by ring)
  have hi := thirdLaw_spec μ hm hq f hf (summable_of_sum_range_le hn hu)
  exact ⟨hi,le_of_tendsto (thirdLaw_integral μ hm hq f hi).tendsto_sum_nat
    (Eventually.of_forall hu)⟩

theorem thirdLaw_limit (f : ℝ × ℝ → ℝ) (hi : Integrable f (thirdLaw μ q))
    (C : Gap → ℝ) (hc : Integrable C μ)
    (hb : ∀ d : Gap, ∀ x : ℝ, |x| = 2*d.val → ∀ N, |thirdSum f x N| ≤ C d)
    (F : Gap → ℝ) (hl : ∀ d, Tendsto (fun n => thirdMixed q f n d) atTop (𝓝 (F d))) :
    (∫ a, f a ∂thirdLaw μ q) = ∫ d, F d ∂μ := by
  have h : Tendsto (fun n => ∫ d, thirdMixed q f n d ∂μ) atTop (𝓝 (∫ d, F d ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence C
      (fun n => (thirdMixed_integral μ hm hq f n).1.aestronglyMeasurable) hc
      (fun n => ae_of_all _ fun d => ?_) (ae_of_all _ hl)
    rw [Real.norm_eq_abs,thirdMixed]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hq d).1,abs_of_nonneg (sub_nonneg.mpr (hq d).2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb d _ (thirdGap_sign d).1 n) (hq d).1)
      (mul_le_mul_of_nonneg_left (hb d _ (thirdGap_sign d).2 n)
        (sub_nonneg.mpr (hq d).2))).trans_eq (by ring)
  simp_rw [(thirdMixed_integral μ hm hq f _).2] at h
  exact tendsto_nhds_unique (thirdLaw_integral μ hm hq f hi).tendsto_sum_nat h

end ThresholdHC.SharpConstants
end

/-!
# An unbiased score with variance at most three twentieths of mean work

The law records the natural stopping time and the centered payment. There
is no cap and no clipping. Finite inverse gap moment suffices for arbitrary
measurable dependence of sign on gap.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap signMean)

private theorem thirdMass_bound {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    |thirdSum (fun _ => 1) x N| ≤ 1 := by
  have he : balG x N ≤ 1 := by
    induction N with
    | zero => simp
    | succ n ih => exact (balG_decreasing hx n).trans ih
  rw [thirdSum_one,abs_of_nonneg (sub_nonneg.mpr he)]
  exact sub_le_self _ (balG_nonneg hx _)

private theorem thirdWork_bound (d : Gap) (x : ℝ) (hd : |x| = 2*d.val) (N : ℕ) :
    |thirdSum (fun a => a.1) x N| ≤ (d:ℝ)⁻¹ := by
  obtain ⟨hx,h0,he⟩ := thirdGap d hd
  change |∑ n ∈ range N, thirdWork x n| ≤ _
  rw [abs_of_nonneg (sum_nonneg fun n _ => thirdWork_nonneg hx n),thirdWork_partial,← he]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (balG_nonneg hx N))).trans
    (((thirdG_hasSum hx h0).summable.sum_le_tsum (range N) fun n _ => balG_nonneg hx n).trans_eq
      (thirdG_hasSum hx h0).tsum_eq)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ)

include hm hq

/-- Almost sure termination, with no inverse moment assumption. -/
theorem thirdLaw_probability : IsProbabilityMeasure (thirdLaw μ q) := by
  have hi := (thirdLaw_nonneg_bound μ hm hq (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => 1) (integrable_const _) (fun d x hd N =>
      (le_abs_self _).trans (thirdMass_bound (thirdGap d hd).1 N))).1
  have he : (∫ _ : ℝ × ℝ, (1:ℝ) ∂thirdLaw μ q) = ∫ _ : Gap, (1:ℝ) ∂μ := by
    refine thirdLaw_limit μ hm hq _ hi (fun _ => 1) (integrable_const _)
      (fun d x hd => thirdMass_bound (thirdGap d hd).1) _ ?_
    intro d
    obtain ⟨hp,hp'⟩ := thirdGap_sign d
    obtain ⟨h₁,h₂,_⟩ := thirdGap d hp
    obtain ⟨h₃,h₄,_⟩ := thirdGap d hp'
    have h := ((thirdMass_limit h₁ h₂).const_mul (q d)).add
      ((thirdMass_limit h₃ h₄).const_mul (1-q d))
    rw [show q d*1+(1-q d)*1=1 by ring] at h
    exact h
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

include hI

theorem thirdLaw_work :
    Integrable (fun a => a.1) (thirdLaw μ q) ∧
    (∫ a, a.1 ∂thirdLaw μ q) = inspectMoment μ := by
  have hi := (thirdLaw_nonneg_bound μ hm hq (fun a => |a.1|) (fun _ => abs_nonneg _)
    (fun d : Gap => (d:ℝ)⁻¹) hI (fun d x hd N => by
      rw [thirdSum_work]
      exact (le_abs_self _).trans (thirdWork_bound d x hd N))).1
  have hi' : Integrable (fun a => a.1) (thirdLaw μ q) :=
    hi.mono' measurable_fst.aestronglyMeasurable (ae_of_all _ fun a => (Real.norm_eq_abs a.1).le)
  refine ⟨hi',thirdLaw_limit μ hm hq _ hi' _ hI thirdWork_bound (fun d : Gap => (d:ℝ)⁻¹) ?_⟩
  intro d
  obtain ⟨hp,hp'⟩ := thirdGap_sign d
  obtain ⟨h₁,h₂,e₁⟩ := thirdGap d hp
  obtain ⟨h₃,h₄,e₂⟩ := thirdGap d hp'
  have h := ((thirdWork_limit h₁ h₂).const_mul (q d)).add
    ((thirdWork_limit h₃ h₄).const_mul (1-q d))
  rw [e₁,e₂,show q d*(d:ℝ)⁻¹+(1-q d)*(d:ℝ)⁻¹=(d:ℝ)⁻¹ by ring] at h
  exact h

theorem thirdLaw_second :
    MemLp (fun a => a.2) 2 (thirdLaw μ q) ∧
    (∫ a, a.2^2 ∂thirdLaw μ q) ≤ 3/20 * inspectMoment μ := by
  have h := thirdLaw_nonneg_bound μ hm hq (fun a => a.2^2) (fun _ => sq_nonneg _)
    (fun d : Gap => 3/20*(d:ℝ)⁻¹) (hI.const_mul _) (fun d x hd N => by
      obtain ⟨hx,h0,e⟩ := thirdGap d hd
      rw [← e]
      exact thirdSq_bound hx h0 N)
  rw [integral_const_mul] at h
  exact ⟨(memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr h.1,h.2⟩

theorem thirdLaw_mean :
    (∫ a, a.2 ∂thirdLaw μ q) = signMean μ q - 1/2 := by
  let _ := thirdLaw_probability μ hm hq
  have hi := (thirdLaw_second μ hm hq hI).1.integrable (by norm_num)
  have he : (∫ d, q d - 1/2 ∂μ) = signMean μ q - 1/2 := by
    have hiq := Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all μ hq)
    rw [integral_sub hiq (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  rw [← he]
  refine thirdLaw_limit μ hm hq _ hi (fun d : Gap => 1+3/20*(d:ℝ)⁻¹)
    ((integrable_const _).add (hI.const_mul _)) ?_ _ ?_
  · intro d x hd N
    obtain ⟨hx,h0,e⟩ := thirdGap d hd
    rw [← e]
    exact thirdSum_pay_bound hx h0 N
  · intro d
    obtain ⟨hp,hp'⟩ := thirdGap_sign d
    obtain ⟨h₁,h₂,_⟩ := thirdGap d hp
    obtain ⟨h₃,h₄,_⟩ := thirdGap d hp'
    have h := ((thirdPay_limit h₁ h₂).const_mul (q d)).add
      ((thirdPay_limit h₃ h₄).const_mul (1-q d))
    rw [hp,hp',neg_div,div_self h₂,show q d*(1/2)+(1-q d)*(-1/2)=q d-1/2 by ring] at h
    exact h

/-- The returned Y includes the half-unit intercept. The left coordinate
of the joint law is the total number of flips at natural termination. -/
theorem third_score :
    let P := thirdLaw μ q
    let Y := fun a : ℝ × ℝ => 1/2+a.2
    IsProbabilityMeasure P ∧ Integrable (fun a => a.1) P ∧ MemLp Y 2 P ∧
    (∫ a, Y a ∂P) = signMean μ q ∧ (∫ a, a.1 ∂P) = inspectMoment μ ∧
    variance Y P ≤ 3/20 * inspectMoment μ := by
  intro P Y
  let _ : IsProbabilityMeasure P := thirdLaw_probability μ hm hq
  obtain ⟨hc,he⟩ := thirdLaw_work μ hm hq hI
  obtain ⟨hz,hv⟩ := thirdLaw_second μ hm hq hI
  refine ⟨inferInstance,hc,(memLp_const (1/2:ℝ)).add hz,?_,he,?_⟩
  · unfold Y P
    rw [integral_add (integrable_const _) (hz.integrable (by norm_num)),integral_const,
      probReal_univ,one_smul,thirdLaw_mean μ hm hq hI]
    ring
  · rw [show Y = (fun a : ℝ × ℝ => 1/2+a.2) from rfl,variance_const_add hz.aestronglyMeasurable]
    exact (variance_le_expectation_sq hz.aestronglyMeasurable).trans hv

/-- The kernels in the two factors can be chosen independently, so the
same inequality controls the product of their separate worst cases. -/
theorem third_score_product {r : Gap → ℝ} (hr : Measurable r)
    (hr' : ∀ d, r d ∈ Set.Icc (0:ℝ) 1) :
    variance (fun a => 1/2+a.2) (thirdLaw μ q) * (∫ a, a.1 ∂thirdLaw μ r) ≤
      3/20 * (inspectMoment μ)^2 := by
  rw [(thirdLaw_work μ hr hr' hI).2,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (third_score μ hm hq hI).2.2.2.2.2
    (inspectMoment_pos μ hI).le

end ThresholdHC.SharpConstants
end
