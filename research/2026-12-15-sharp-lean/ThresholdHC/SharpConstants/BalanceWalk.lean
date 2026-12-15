import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import ThresholdHC.SharpConstants.CallMoments
import ThresholdHC.SharpConstants.CompletedAverages

/-! # The single-coin balance walk of Appendix A -/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Finset

/-- Probability of remaining active after n flips, at head count k. -/
def balLive (x : ℝ) (n k : ℕ) :=
  (2:ℝ)⁻¹^n * (n.choose k:ℝ)^2 * ((1+x)/2)^k * ((1-x)/2)^(n-k)

def balG (x : ℝ) (n : ℕ) := ∑ k ∈ Finset.range (n+1), balLive x n k

/-- Mass arriving at k heads on the next step from row n. -/
def balArrive (x : ℝ) (n k : ℕ) :=
  (if k=0 then 0 else (1+x)/2 * balLive x n (k-1)) +
  (if k=n+1 then 0 else (1-x)/2 * balLive x n k)

@[simp] theorem balG_zero (x : ℝ) : balG x 0 = 1 := by simp [balG,balLive]

theorem balLive_nonneg {x : ℝ} (hx : |x| ≤ 1) (n k : ℕ) : 0 ≤ balLive x n k := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hp : 0 ≤ 1+x := by linarith
  have hm : 0 ≤ 1-x := by linarith
  unfold balLive
  positivity

theorem balG_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : 0 ≤ balG x n :=
  Finset.sum_nonneg fun k _ => balLive_nonneg hx n k

@[simp] theorem balG_one (x : ℝ) : balG x 1 = 1/2 := by
  simp [balG, Finset.sum_range_succ, balLive]
  ring

theorem balLive_neg (x : ℝ) (n k : ℕ) (hk : k ≤ n) :
    balLive (-x) n k = balLive x n (n-k) := by
  rw [balLive, balLive, Nat.choose_symm hk, show n-(n-k)=k by omega, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring

theorem balG_neg (x : ℝ) (n : ℕ) : balG (-x) n = balG x n := by
  unfold balG
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel]
  exact balLive_neg x n k (by simp only [Finset.mem_range] at hk; omega)

private theorem bal_plus (x : ℝ) (n k : ℕ) :
    (n+1:ℝ)^2 * (if k=0 then 0 else (1+x)/2 * balLive x n (k-1)) =
      2 * (k:ℝ)^2 * balLive x (n+1) k := by
  cases k with
  | zero => simp
  | succ k =>
    have h : (n+1:ℝ) * n.choose k = ((n+1).choose (k+1):ℝ) * (k+1:ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    simp only [Nat.succ_ne_zero, ite_false, Nat.sub_zero, balLive, Nat.succ_sub_succ_eq_sub,
      Nat.cast_add, Nat.cast_one, pow_succ]
    have h' := congrArg (fun t : ℝ => t^2) h
    linear_combination ((2:ℝ)⁻¹^n * ((1+x)/2)^k * ((1+x)/2) * ((1-x)/2)^(n-k)) * h'

private theorem bal_minus (x : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    (n+1:ℝ)^2 * (if k=n+1 then 0 else (1-x)/2 * balLive x n k) =
      2 * (n+1-k:ℝ)^2 * balLive x (n+1) k := by
  by_cases h : k = n+1
  · subst k; simp
  rw [ite_eq_right h, balLive, balLive, show n+1-k=n-k+1 by omega, pow_succ, pow_succ]
  have hc : (n.choose k:ℝ) * (n+1:ℝ) = ((n+1).choose k:ℝ) * (n+1-k:ℝ) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one] using e
  have h' := congrArg (fun t : ℝ => t^2) hc
  linear_combination ((2:ℝ)⁻¹^n * ((1+x)/2)^k * ((1-x)/2)^(n-k) * ((1-x)/2)) * h'

/-- The probability of arriving at each state is its desired surviving mass
times the reciprocal of the continuation probability. -/
theorem balArrive_eq (x : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    balArrive x n k = balLive x (n+1) k * (1 + (2*k-(n+1):ℝ)^2/(n+1:ℝ)^2) := by
  unfold balArrive
  apply mul_left_cancel₀ (show (n+1:ℝ)^2 ≠ 0 by positivity)
  rw [mul_add, bal_plus, bal_minus _ _ _ hk]
  field_simp
  ring

theorem bal_continue (x : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    balArrive x n k * (1 - (2*k-(n+1):ℝ)^2/((n+1:ℝ)^2+(2*k-(n+1):ℝ)^2)) =
      balLive x (n+1) k := by
  rw [balArrive_eq _ _ _ hk]
  field_simp
  ring

private theorem bal_split_sum (x : ℝ) (n : ℕ) (F G : ℕ → ℝ) :
    (∑ k ∈ range (n+2), ((if k=0 then 0 else (1+x)/2 * balLive x n (k-1)) * F k +
      (if k=n+1 then 0 else (1-x)/2 * balLive x n k) * G k)) =
    ∑ k ∈ range (n+1), balLive x n k * (((1+x)/2)*F (k+1)+((1-x)/2)*G k) := by
  rw [sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ
    (fun k => (if k=n+1 then 0 else (1-x)/2 * balLive x n k) * G k)]
  simp only [Nat.succ_ne_zero, ite_false, ite_true, Nat.add_sub_cancel, zero_mul, add_zero,
    ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [ite_eq_right (Finset.mem_range.mp hk).ne]
  ring

theorem balArrive_sum (x : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (n+2), balArrive x n k * F k) =
      ∑ k ∈ range (n+1), balLive x n k * (((1+x)/2)*F (k+1)+((1-x)/2)*F k) := by
  simpa only [balArrive, add_mul] using bal_split_sum x n F F

/-- Signed parent transport. The difference of the incoming contributions
is proportional to the live balance, before applying any test function. -/
theorem balLive_signed (x : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (n+2), balLive x (n+1) k * (2*k-(n+1):ℝ) * F k) =
      (n+1:ℝ)/2 * ∑ k ∈ range (n+1), balLive x n k *
        (((1+x)/2)*F (k+1)+((1-x)/2)*(-F k)) := by
  rw [← bal_split_sum x n F (fun k => -F k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := bal_minus x n k (by simp only [Finset.mem_range] at hk; omega)
  apply mul_left_cancel₀ (show (n+1:ℝ) ≠ 0 by positivity)
  linarith only [congrArg (fun z : ℝ => z * F k) (bal_plus x n k),
    congrArg (fun z : ℝ => z * F k) h]

theorem balLive_moment (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+2), balLive x (n+1) k * (2*k-(n+1):ℝ)) =
      (n+1:ℝ)*x/2*balG x n := by
  have h := balLive_signed x n (fun _ => 1)
  simp only [mul_one, show (1+x)/2+(1-x)/2*(-1)=x by ring, ← Finset.sum_mul] at h
  rw [h, balG]
  ring

theorem balArrive_total (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+2), balArrive x n k) = balG x n := by
  simpa only [mul_one, show (1+x)/2+(1-x)/2=1 by ring, balG] using
    balArrive_sum x n (fun _ => 1)

theorem balG_decreasing {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : balG x (n+1) ≤ balG x n := by
  rw [← balArrive_total x n]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [balArrive_eq _ _ _ (by simp only [Finset.mem_range] at hk; omega)]
  exact le_mul_of_one_le_right (balLive_nonneg hx _ _) (le_add_of_nonneg_right (by positivity))

theorem balLive_sq (x : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+2), balLive x (n+1) k * (2*k-(n+1):ℝ)^2) =
      (n+1:ℝ)^2 * (balG x n - balG x (n+1)) := by
  rw [← balArrive_total x n, balG, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [balArrive_eq _ _ _ (by simp only [Finset.mem_range] at hk; omega)]
  field_simp
  ring

/-- The order-two recurrence follows from the same signed transport
with the balance as test function. No Fourier inversion is needed. -/
theorem balG_recurrence (x : ℝ) (n : ℕ) :
    (n+2:ℝ)*balG x (n+2) =
      (n+1+1/2:ℝ)*balG x (n+1) - (n+1:ℝ)*(x/2)^2*balG x n := by
  have h := balLive_signed x (n+1) (fun k => (2*k-((n+1:ℕ)+1):ℝ))
  simp only [mul_assoc, ← sq] at h
  have he' (k : ℕ) :
      balLive x (n+1) k * ((1+x)/2 * (2*((k+1:ℕ):ℝ)-((n+1:ℕ)+1:ℝ)) +
        (1-x)/2 * -(2*k-((n+1:ℕ)+1):ℝ)) =
      balLive x (n+1) k + x * (balLive x (n+1) k * (2*k-(n+1):ℝ)) := by
    push_cast
    ring
  simp only [he', Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [balLive_sq, balLive_moment] at h
  change _ = _ * (balG x (n+1) + _) at h
  push_cast at h
  apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
  linarith only [h]

private theorem bal_sqrt_step {m : ℝ} (hm : 1 ≤ m) :
    (m-1/2) * √(m+1) ≤ m * √m := by
  have hp : 0 < m := by linarith
  have hs : ((m-1/2) * √(m+1))^2 ≤ (m * √m)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
    linarith
  exact le_of_sq_le_sq hs (by positivity)

/-- The decreasing survival sequence in the second term of the recurrence
yields an exponential contraction on top of the fair square-root decay. -/
theorem balG_tail {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    balG x n ≤ exp (-(x^2)/8)^n / √(n+1:ℝ) := by
  let q := exp (-(x^2)/8)
  have he : 1-x^2/8 ≤ q := by unfold q; linarith [Real.add_one_le_exp (-(x^2)/8)]
  have hp : 0 < q := exp_pos _
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [balG_one, pow_one, le_div_iff₀ (by positivity)]
    change _ ≤ q
    have hu : x^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hx (n:=2)
    norm_num
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  | more n _ ih =>
    let m : ℝ := n+2
    have hm : 1 ≤ m := by unfold m; linarith
    have hm0 : 0 < m := by linarith
    have h₁ : m * balG x (n+2) ≤ (m-1/2) * q * balG x (n+1) := by
      have hh := mul_le_mul_of_nonneg_left (balG_decreasing hx n)
        (show 0 ≤ (n+1:ℝ)*(x/2)^2 by positivity)
      have hd : (n+1+1/2:ℝ) - (n+1:ℝ)*(x/2)^2 ≤ (m-1/2)*q := by
        have h := mul_le_mul_of_nonneg_left he (show 0 ≤ m-1/2 by linarith)
        unfold m at *
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x), sq_nonneg x]
      have ht := mul_le_mul_of_nonneg_right hd (balG_nonneg hx (n+1))
      unfold m at *
      linarith only [balG_recurrence x n, hh, ht]
    have h₂ : balG x (n+1) ≤ q^(n+1)/√m := by
      push_cast at ih
      rw [show (n:ℝ)+1+1=m by unfold m; ring] at ih
      exact ih
    rw [Nat.cast_add, Nat.cast_ofNat]
    change balG x (n+2) ≤ q^(n+2)/√(m+1)
    apply le_of_mul_le_mul_left _ hm0
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (by linarith) hp.le)).trans ?_)
    rw [pow_succ q (n+1)]
    field_simp
    linarith [bal_sqrt_step hm]

theorem balG_summable {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) : Summable (balG x) := by
  have hh : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have hq : exp (-(x^2)/8) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact Summable.of_nonneg_of_le (balG_nonneg hh) (fun n =>
    (balG_tail hh n).trans (div_le_self (by positivity) (Real.one_le_sqrt.mpr (by simp))))
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq)

end ThresholdHC.SharpConstants
end

/-!
# Finite expectations for a capped balance walk

A natural stop and a forced stop both pay the final signed balance
divided by four. Thus increasing the cap changes the value only on
the old live row, where the next increment is still a fresh flip.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

def balS (n k : ℕ) := (2*k-n:ℝ)

/-- Natural stop at flip n+1 and head count k. -/
def balStop (x : ℝ) (n k : ℕ) := balLive x (n+1) k * (balS (n+1) k)^2/(n+1:ℝ)^2

/-- Expectation at fixed signed drift, for a test function of (cost,score). -/
def balValue (x : ℝ) (N : ℕ) (g : ℝ × ℝ → ℝ) :=
  (∑ n ∈ range N, ∑ k ∈ range (n+2), balStop x n k * g ((n:ℝ)+1,balS (n+1) k/4)) +
    ∑ k ∈ range (N+1), balLive x N k * g (N,balS N k/4)

@[simp] theorem balValue_zero (x : ℝ) (g : ℝ × ℝ → ℝ) :
    balValue x 0 g = g (0,0) := by
  simp [balValue,balLive,balS]

theorem balStop_nonneg {x : ℝ} (hx : |x| ≤ 1) (n k : ℕ) : 0 ≤ balStop x n k :=
  div_nonneg (mul_nonneg (balLive_nonneg hx _ _) (sq_nonneg _)) (sq_nonneg _)

theorem balS_succ (n k : ℕ) : balS (n+1) (k+1) = balS n k + 1 := by
  simp only [balS,Nat.cast_add,Nat.cast_one]
  ring

theorem balS_pred (n k : ℕ) : balS (n+1) k = balS n k - 1 := by
  simp only [balS,Nat.cast_add,Nat.cast_one]
  ring

theorem balS_reflect (n k : ℕ) (hk : k ≤ n) : balS n (n-k) = -balS n k := by
  rw [balS,balS,Nat.cast_sub hk]
  ring

theorem balStop_add_live (x : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    balStop x n k + balLive x (n+1) k = balArrive x n k := by
  rw [balArrive_eq x n k hk,balStop,balS,Nat.cast_add,Nat.cast_one]
  ring

theorem balValue_step (x : ℝ) (N : ℕ) (g : ℝ × ℝ → ℝ) :
    balValue x (N+1) g = balValue x N g +
      ∑ k ∈ range (N+1), balLive x N k *
        (((1+x)/2) * g ((N:ℝ)+1,(balS N k+1)/4) +
          ((1-x)/2) * g ((N:ℝ)+1,(balS N k-1)/4) - g (N,balS N k/4)) := by
  unfold balValue
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one, add_assoc,
    ← sum_add_distrib, add_assoc]
  simp only [mul_sub, sum_sub_distrib, add_sub_cancel]
  congr 1
  have he := balArrive_sum x N (fun k => g ((N:ℝ)+1,balS (N+1) k/4))
  simp only [balS_succ,balS_pred] at he
  rw [← he]
  refine sum_congr rfl fun k hk => ?_
  rw [← add_mul,balStop_add_live x N k (by have := mem_range.mp hk; omega),balS_pred]

theorem balValue_one (x : ℝ) (N : ℕ) : balValue x N (fun _ => 1) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [balValue_step,ih]
    simp only [show (1+x)/2*1+(1-x)/2*1-1=0 by ring,mul_zero,sum_const_zero,add_zero]

end ThresholdHC.SharpConstants
end

/-!
# Generating function and capped lifetime of the balance walk

The Cauchy square of the generating series satisfies a constant-coefficient
recurrence. This recovers the generating function from the live-mass
recursion without integration or term-by-term differentiation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real Finset

private theorem bal_pair_symmetry (g : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    2 * (∑ k ∈ range (n+1), (k+c:ℝ) * g k * g (n-k)) =
      (n+2*c:ℝ) * ∑ k ∈ range (n+1), g k * g (n-k) := by
  let f (k : ℕ) := (k+c:ℝ)*g k*g (n-k)
  have he := Finset.sum_range_reflect f (n+1)
  change 2 * (∑ k ∈ range (n+1), f k) = _
  rw [two_mul]
  conv_lhs => lhs; rw [← he]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h : k ≤ n := by simp only [Finset.mem_range] at hk; omega
  unfold f
  rw [Nat.add_sub_cancel, show n-(n-k)=k by omega, Nat.cast_sub h]
  ring

private theorem bal_pair_recursion (g : ℕ → ℝ) (z d : ℝ)
    (hr : ∀ k : ℕ, (k+1:ℝ) * g (k+1) =
      z * (k+1/2:ℝ) * g k - d * k * g (k-1)) (n : ℕ) :
    (∑ k ∈ range (n+2+1), g k * g (n+2-k)) =
      z * (∑ k ∈ range (n+1+1), g k * g (n+1-k)) -
      d * ∑ k ∈ range (n+1), g k * g (n-k) := by
  have ha := bal_pair_symmetry g (n+2) 0
  rw [Finset.sum_range_succ'] at ha
  simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, add_zero, hr, sub_mul, Finset.sum_sub_distrib] at ha
  have hb := bal_pair_symmetry g (n+1) (1/2)
  have hc := bal_pair_symmetry g n 1
  have he : (∑ k ∈ range (n+2), d * (k:ℝ) * g (k-1) * g (n+1-k)) =
      d * ∑ k ∈ range (n+1), (k+1:ℝ) * g k * g (n-k) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hf : (∑ k ∈ range (n+2), z * (k+1/2:ℝ) * g k * g (n+1-k)) =
      z * ∑ k ∈ range (n+2), (k+1/2:ℝ) * g k * g (n+1-k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hf] at ha
  push_cast at hb
  apply mul_left_cancel₀ (show (n+2:ℝ) ≠ 0 by positivity)
  linarith only [ha, congrArg (z * ·) hb, congrArg (d * ·) hc]

private theorem bal_generate_aux (g : ℕ → ℝ) (z d : ℝ) (hs : Summable g)
    (h0 : g 0 = 1) (h1 : g 1 = z/2)
    (hr : ∀ k : ℕ, (k+1:ℝ) * g (k+1) =
      z * (k+1/2:ℝ) * g k - d * k * g (k-1)) :
    (1-z+d)*(∑' n, g n)^2 = 1 := by
  let f (n : ℕ) := ∑ k ∈ range (n+1), g k * g (n-k)
  have hf : HasSum f ((∑' n, g n)*(∑' n, g n)) :=
    hasSum_sum_range_mul_of_summable_norm (by simpa only [Real.norm_eq_abs] using hs.abs) (by simpa only [Real.norm_eq_abs] using hs.abs)
  have hf0 : f 0 = 1 := by simp [f,h0]
  have hf1 : f 1 = z := by simp [f,Finset.sum_range_succ,h0,h1]
  have he : ∀ n : ℕ, f (n+2) = z * f (n+1) - d*f n := bal_pair_recursion g z d hr
  have hs₁ : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr hf.summable
  have h₂ := hs₁.tsum_eq_zero_add
  have h₃ := hf.summable.tsum_eq_zero_add
  simp only [he, hf1, Summable.tsum_sub (hs₁.mul_left z) (hf.summable.mul_left d),
    tsum_mul_left] at h₂
  rw [hf0] at h₃
  rw [sq, ← hf.tsum_eq]
  linarith only [h₂, h₃, congrArg (z * ·) h₃]

/-- The probability generating series of the survival probabilities,
including the endpoint z = 1. -/
theorem balG_generating {x z : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun n => balG x n * z^n) (1 / √(1-z+(x/2)^2*z^2)) := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  let g (n : ℕ) := balG x n * z^n
  have hn (n : ℕ) : 0 ≤ g n := mul_nonneg (balG_nonneg hx' n) (pow_nonneg hz.1 n)
  have hs : Summable g := Summable.of_nonneg_of_le hn
    (fun n => mul_le_of_le_one_right (balG_nonneg hx' n) (pow_le_one₀ hz.1 hz.2))
    (balG_summable h0 hx)
  have hr (k : ℕ) : (k+1:ℝ) * g (k+1) =
      z * (k+1/2:ℝ) * g k - ((x/2)^2*z^2) * k * g (k-1) := by
    cases k with
    | zero => simp [g]; ring
    | succ k =>
      unfold g
      rw [Nat.add_sub_cancel, pow_succ z (k+1), pow_succ z k]
      push_cast
      linarith only [congrArg (fun y : ℝ => y*z^k*z^2) (balG_recurrence x k)]
  have he := bal_generate_aux g z ((x/2)^2*z^2) hs (by simp [g]) (by simp [g]; ring) hr
  have hp : 0 < 1-z+(x/2)^2*z^2 := by
    rcases hz.2.eq_or_lt with rfl | h
    · norm_num; positivity
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (by positivity)
  have hsq := congrArg Real.sqrt he
  rw [Real.sqrt_mul hp.le, Real.sqrt_sq (tsum_nonneg hn), Real.sqrt_one] at hsq
  exact ((eq_div_iff (Real.sqrt_pos.mpr hp).ne').mpr
    ((mul_comm _ _).trans hsq)) ▸ hs.hasSum

theorem balG_hasSum {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) : HasSum (balG x) (2/x) := by
  have h := balG_generating h0 hx (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  simp only [one_pow, mul_one, sub_self, zero_add, Real.sqrt_sq (show 0 ≤ x/2 by positivity),
    one_div, inv_div] at h
  exact h

theorem balG_step {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    balG x (n+1) ≤ exp (-(x^2)/8)*balG x n := by
  have he : 1-x^2/8 ≤ exp (-(x^2)/8) := by linarith [Real.add_one_le_exp (-(x^2)/8)]
  cases n with
  | zero =>
    rw [balG_one,balG_zero,mul_one]
    have hu : x^2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) hx (n:=2)
    linarith
  | succ n =>
    have h := mul_le_mul_of_nonneg_left (balG_decreasing hx n)
        (show 0 ≤ (n+1:ℝ)*(x/2)^2 by positivity)
    have hd : (n+1+1/2:ℝ) - (n+1:ℝ)*(x/2)^2 ≤ (n+2:ℝ)*exp (-(x^2)/8) := by
      linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (n+2:ℝ) by positivity),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg x)]
    have ht := mul_le_mul_of_nonneg_right hd (balG_nonneg hx (n+1))
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+2 by positivity)
    linarith only [balG_recurrence x n,h,ht]

theorem balG_cap {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) (N : ℕ) :
    0 ≤ (∑ n ∈ Finset.range N, balG x n) ∧
    (∑ n ∈ Finset.range N, balG x n) ≤ 2 * min (√(N:ℝ)) (1/x) ∧
    2/x - (∑ n ∈ Finset.range N, balG x n) ≤ 34*exp (-((x * √(N:ℝ))^2)/16) / x := by
  have hx' : |x| ≤ 1 := by rwa [abs_of_pos h0]
  have hs := (balG_hasSum h0 hx).summable
  have ht := (balG_hasSum h0 hx).tsum_eq
  refine ⟨sum_nonneg fun n _ => balG_nonneg hx' n, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · induction N with
      | zero => simp
      | succ m ih =>
        have hsqrt : 1 / √(m+1:ℝ) ≤ 2*(√(m+1:ℝ)-√(m:ℝ)) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg (√(m+1:ℝ)-√(m:ℝ)), Real.sq_sqrt (Nat.cast_nonneg m),
            Real.sq_sqrt (show (0:ℝ) ≤ m+1 by positivity)]
        have hq : exp (-(x^2)/8)^m ≤ 1 := pow_le_one₀ (exp_pos _).le
          (Real.exp_le_one_iff.mpr (by nlinarith))
        have hu := (balG_tail hx' m).trans
          ((div_le_div_of_nonneg_right hq (by positivity)).trans hsqrt)
        rw [Finset.sum_range_succ]; push_cast; linarith
    · have h := hs.sum_le_tsum (range N) fun n _ => balG_nonneg hx' n
      rw [ht] at h
      rwa [← mul_div_assoc, mul_one]
  · have hshift (n m : ℕ) : balG x (n+m) ≤ exp (-(x^2)/8)^m * balG x n := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc]
        exact (balG_step hx' (n+m)).trans (mul_le_mul_of_nonneg_left ih (exp_pos _).le)
    have hs' : Summable (fun i => balG x (i+N)) := (summable_nat_add_iff N).mpr hs
    have hle := hs'.tsum_le_tsum (fun n => hshift n N) (hs.mul_left (exp (-(x^2)/8)^N))
    rw [tsum_mul_left, ht, ← Real.exp_nat_mul] at hle
    have he := hs.sum_add_tsum_nat_add N
    rw [ht] at he
    rw [← eq_sub_iff_add_eq'.mpr he]
    apply hle.trans
    rw [← mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),mul_comm _ (2:ℝ)]
    gcongr
    · norm_num
    · nlinarith [mul_nonneg (sq_nonneg x) (Nat.cast_nonneg (α:=ℝ) N)]

end ThresholdHC.SharpConstants
end

/-!
# A finite fourth-moment estimate for the balance walk

On a live row, multiplication by the square of the balance converts
survival mass into stopping mass times the squared depth. This gives
both the second and third moments needed in the fourth-power increment.
A nonnegative remainder at the last live row then proves a uniform
comparison with the second moment of cost.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

private def liveMoment (x : ℝ) (n i : ℕ) :=
  ∑ k ∈ range (n+1), balLive x n k * balS n k ^ i

private theorem liveMoment_first (x : ℝ) (n : ℕ) :
    liveMoment x (n+1) 1 = ((n:ℝ)+1) * x / 2 * balG x n := by
  simpa only [liveMoment, balS, pow_one, Nat.cast_add, Nat.cast_one]
    using balLive_moment x n

private theorem liveMoment_shift (x : ℝ) (n i : ℕ) :
    liveMoment x (n+1) (i+2) = ((n:ℝ)+1)^2 *
      ((∑ k ∈ range (n+2), balArrive x n k * balS (n+1) k ^ i) - liveMoment x (n+1) i) := by
  unfold liveMoment
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [← balStop_add_live x n k (by have := mem_range.mp hk; omega),balStop,pow_add]
  field_simp
  ring

private theorem liveMoment_two (x : ℝ) (n : ℕ) :
    liveMoment x (n+1) 2 = ((n:ℝ)+1)^2 * (balG x n - balG x (n+1)) := by
  rw [liveMoment_shift x n 0,balArrive_sum]
  simp only [liveMoment,balG,pow_zero,mul_one,show (1+x)/2+(1-x)/2=1 by ring]

private theorem liveMoment_three (x : ℝ) (n : ℕ) :
    liveMoment x (n+1) 3 = ((n:ℝ)+1)^2 *
      (liveMoment x n 1 + x * balG x n - liveMoment x (n+1) 1) := by
  rw [liveMoment_shift x n 1,balArrive_sum]
  congr 2
  unfold liveMoment balG
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [balS_succ,balS_pred]
  ring

/-- A square on the next live row controls drift squared by the one-step
loss of survival mass. -/
theorem balG_drift {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    x^2 * balG x n ≤ 4 * (balG x n - balG x (n+1)) := by
  have ht : 0 ≤ liveMoment x (n+1) 2 :=
    sum_nonneg fun k _ => mul_nonneg (balLive_nonneg hx _ _) (sq_nonneg _)
  rw [liveMoment_two] at ht
  have hz : 0 ≤ 4 * liveMoment x (n+1) 2 - 4 * ((n:ℝ)+1) * x * liveMoment x (n+1) 1 +
      (((n:ℝ)+1)*x)^2 * balG x (n+1) := by
    unfold liveMoment balG
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_nonneg
    intro k _
    have hi := mul_nonneg (balLive_nonneg hx (n+1) k)
      (sq_nonneg (2*balS (n+1) k - ((n:ℝ)+1)*x))
    linarith only [hi]
  rw [liveMoment_two,liveMoment_first] at hz
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
  linarith only [hz,mul_nonneg (sq_nonneg x) ht]

private theorem liveMoment_drift_nonneg {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ x * liveMoment x n 1 := by
  cases n with
  | zero => simp [liveMoment,balS]
  | succ n =>
    rw [liveMoment_first]
    have h := mul_nonneg (sq_nonneg x) (balG_nonneg hx n)
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) h]

private theorem balValue_fourth_step (x : ℝ) (n : ℕ) :
    256 * balValue x (n+1) (fun a => a.2 ^ 4) =
      256 * balValue x n (fun a => a.2 ^ 4) +
      (4*x*liveMoment x n 3 + 6*liveMoment x n 2 +
        4*x*liveMoment x n 1 + balG x n) := by
  rw [balValue_step,mul_add]
  congr 1
  unfold liveMoment balG
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

private theorem fourth_row_bound {n x g h : ℝ} (hn : 1 ≤ n) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hd : x^2*g ≤ 4*(g-h)) (u : ℝ) :
    4*x*(n^2*(u+x*g-n*x/2*g)) + 6*(n^2*(g-h)) + 4*x*(n*x/2*g) + h +
        4*(n+1)^2*x*(n*x/2*g) + 54*(n+1)^2*h ≤
      4*n^2*x*u + 54*n^2*g + 256*(2*n+1)*h := by
  have hn₀ : 0 ≤ n := by linarith
  have hg' : 0 ≤ g-h := by linarith only [hd,mul_nonneg (sq_nonneg x) hg]
  have hi := mul_le_mul_of_nonneg_left hd (show 0 ≤ 8*n^2+4*n by positivity)
  have hj := mul_nonneg (mul_nonneg hn₀ (sub_nonneg.mpr hn)) hg'
  linarith only [hi,hj,hh,mul_nonneg hn₀ hh]

/-- Retain the last live row in the induction. Its first moment cancels
the cubic term from the fourth-power increment at the next step. -/
private theorem balValue_fourth_aux {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    256 * balValue x (N+1) (fun a => a.2 ^ 4) +
      4*((N:ℝ)+1)^2*x*liveMoment x N 1 + 54*((N:ℝ)+1)^2*balG x N ≤
        256 * ∑ n ∈ range (N+1), (2*(n:ℝ)+1)*balG x n := by
  induction N with
  | zero =>
    rw [balValue_fourth_step]
    norm_num [liveMoment,balS]
  | succ N ih =>
    rw [balValue_fourth_step x (N+1),liveMoment_three,liveMoment_two,
      liveMoment_first,sum_range_succ _ (N+1),Nat.cast_succ]
    have hr := fourth_row_bound (show 1 ≤ (N:ℝ)+1 by simp)
      (balG_nonneg hx N) (balG_nonneg hx (N+1)) (balG_drift hx N) (liveMoment x N 1)
    linarith only [ih,hr]

/-- At every cap the fourth score moment is at most the cost second moment. -/
theorem balValue_fourth_le {x : ℝ} (hx : |x| ≤ 1) (N : ℕ) :
    balValue x N (fun a => a.2 ^ 4) ≤ ∑ n ∈ range N, (2*(n:ℝ)+1)*balG x n := by
  cases N with
  | zero => simp
  | succ N =>
    have h₁ := mul_nonneg (show 0 ≤ 4*((N:ℝ)+1)^2 by positivity)
      (liveMoment_drift_nonneg hx N)
    have h₂ := mul_nonneg (show 0 ≤ 54*((N:ℝ)+1)^2 by positivity) (balG_nonneg hx N)
    linarith only [balValue_fourth_aux hx N,h₁,h₂]

end ThresholdHC.SharpConstants
end

/-!
# Reflection and the first two moments of a capped balance walk

The identities apply to each signed drift, including deterministic coins.
They follow from the finite one-step expansion and the recurrence for
the surviving mass, without any optional stopping assumptions.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Finset

@[fun_prop] theorem continuous_balG (N : ℕ) : Continuous (fun x => balG x N) := by
  unfold balG balLive
  fun_prop

@[fun_prop] theorem continuous_balValue (N : ℕ) (g : ℝ × ℝ → ℝ) :
    Continuous (fun x => balValue x N g) := by
  unfold balValue balStop balLive
  fun_prop

theorem balValue_neg (x : ℝ) (N : ℕ) (g : ℝ × ℝ → ℝ) :
    balValue (-x) N g = balValue x N (fun a => g (a.1,-a.2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [balValue_step,balValue_step,ih]
    congr 1
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have h : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [Nat.add_sub_cancel,balLive_neg x N k h,balS_reflect N k h]
    rw [show -((-balS N k+1)/4) = (balS N k-1)/4 by ring,
      show -((-balS N k-1)/4) = (balS N k+1)/4 by ring,
      show -(-balS N k/4) = balS N k/4 by ring]
    ring

theorem balValue_cost_test (x : ℝ) (N : ℕ) (g : ℝ → ℝ) :
    balValue x N (fun a => g a.1) =
      g 0 + ∑ n ∈ range N, balG x n * (g ((n:ℝ)+1) - g n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,balValue_step,ih,← add_assoc]
    congr 1
    rw [balG,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    ring

theorem balValue_cost (x : ℝ) (N : ℕ) :
    balValue x N (fun a => a.1) = ∑ n ∈ range N, balG x n := by
  simpa using balValue_cost_test x N id

theorem balValue_cost_sq (x : ℝ) (N : ℕ) :
    balValue x N (fun a => a.1^2) = ∑ n ∈ range N, ((2*n:ℝ)+1)*balG x n := by
  rw [balValue_cost_test x N (fun t => t^2)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem balValue_score (x : ℝ) (N : ℕ) :
    balValue x N (fun a => a.2) = x * (∑ n ∈ range N, balG x n)/4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,mul_add,add_div,balValue_step,ih]
    congr 1
    conv_rhs => rw [balG,mul_sum,div_eq_mul_inv,sum_mul]
    refine sum_congr rfl fun k _ => ?_
    ring

theorem balValue_second_step (x : ℝ) (N : ℕ) :
    balValue x (N+1) (fun a => a.2^2) = balValue x N (fun a => a.2^2) +
      (balG x N + 2*x*(∑ k ∈ range (N+1), balLive x N k * balS N k))/16 := by
  rw [balValue_step]
  congr 1
  conv_rhs => rw [balG,mul_sum,← sum_add_distrib,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The survivor recurrence accounts for the complete boundary term,
including the payment on the last row. -/
theorem balValue_second (x : ℝ) (N : ℕ) :
    balValue x N (fun a => a.2^2) =
      (3*(∑ n ∈ range N, balG x n)-4*N*balG x N)/16 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,balValue_second_step,ih]
    cases N with
    | zero => norm_num [balS]
    | succ n =>
      simp only [balS,Nat.cast_add,Nat.cast_one,balLive_moment]
      linarith only [balG_recurrence x n]

end ThresholdHC.SharpConstants
end

/-!
# The cost-score law of the balance comparator

Both natural stops and all survivors at the cap
contribute to the final score. The sign kernel is arbitrary. When it
is fair the whole joint law is invariant under reflection of the score,
even conditionally on the observed cost.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)

/-- Natural stops and the separate survivor row at the cap. -/
abbrev BalCallIndex (N : ℕ) := ((n : Fin N) × Fin (n.val+2)) ⊕ Fin (N+1)

def balCallPoint (N : ℕ) : BalCallIndex N → ℝ × ℝ
  | .inl ⟨n,k⟩ => ((n.val:ℝ)+1,balS (n.val+1) k.val/4)
  | .inr k => (N,balS N k.val/4)

def balCallWeight (N : ℕ) (x : ℝ) : BalCallIndex N → ℝ
  | .inl ⟨n,k⟩ => balStop x n.val k.val
  | .inr k => balLive x N k.val

theorem balCallWeight_sum (N : ℕ) (x : ℝ) (g : ℝ × ℝ → ℝ) :
    (∑ i, balCallWeight N x i * g (balCallPoint N i)) = balValue x N g := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma,balValue,sum_range,
    sum_range (fun k => balLive x N k * g (N,balS N k/4))]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [sum_range]
  rfl

theorem balCallWeight_total (N : ℕ) (x : ℝ) : ∑ i, balCallWeight N x i = 1 := by
  simpa only [mul_one,balValue_one] using balCallWeight_sum N x (fun _ => 1)

theorem balCallWeight_range (N : ℕ) {x : ℝ} (hx : |x| ≤ 1) (i : BalCallIndex N) :
    balCallWeight N x i ∈ Icc (0:ℝ) 1 := by
  have hn (j : BalCallIndex N) : 0 ≤ balCallWeight N x j := by
    rcases j with ⟨n,k⟩ | k
    · exact balStop_nonneg hx _ _
    · exact balLive_nonneg hx _ _
  exact ⟨hn i,(single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq
    (balCallWeight_total N x)⟩

@[fun_prop] theorem continuous_balCallWeight (N : ℕ) (i : BalCallIndex N) :
    Continuous (fun x => balCallWeight N x i) := by
  rcases i with ⟨n,k⟩ | k
  · simp only [balCallWeight,balStop,balLive]
    fun_prop
  · simp only [balCallWeight,balLive]
    fun_prop

def balCallMix (q : Gap → ℝ) (N : ℕ) (i : BalCallIndex N) (d : Gap) : ℝ :=
  q d*balCallWeight N (2*d.val) i + (1-q d)*balCallWeight N (-(2*d.val)) i

/-- The probability law of (C, Z) used in Appendix A, Z = s_C/4. -/
def balCallLaw (μ : Measure Gap) (q : Gap → ℝ) (N : ℕ) : Measure (ℝ × ℝ) :=
  ∑ i : BalCallIndex N, ENNReal.ofReal (∫ d, balCallMix q N i d ∂μ) •
    Measure.dirac (balCallPoint N i)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  (q : Gap → ℝ) (hm : Measurable q) (hq : ∀ d, q d ∈ Icc (0:ℝ) 1)

include hq in
theorem balCallMix_range (N : ℕ) (i : BalCallIndex N) (d : Gap) :
    balCallMix q N i d ∈ Icc (0:ℝ) 1 := by
  have hd : |2*d.val| ≤ 1 := by rw [abs_le]; constructor <;> linarith [d.property.1,d.property.2]
  have hp := balCallWeight_range N hd i
  have hn := balCallWeight_range N (show |-(2*d.val)| ≤ 1 by rw [abs_neg]; exact hd) i
  have hv := hq d
  have h₀ := sub_nonneg.mpr hv.2
  exact ⟨add_nonneg (mul_nonneg hv.1 hp.1) (mul_nonneg h₀ hn.1),
    (add_le_add (mul_le_of_le_one_right hv.1 hp.2)
      (mul_le_of_le_one_right h₀ hn.2)).trans_eq (by ring)⟩

omit [IsProbabilityMeasure μ] in
theorem balCallLaw_integrable (N : ℕ) (g : ℝ × ℝ → ℝ) :
    Integrable g (balCallLaw μ q N) := by
  apply integrable_finsetSum_measure.mpr
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

include hm hq in
theorem balCallLaw_expectation (N : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ a, g a ∂balCallLaw μ q N) =
      ∫ d, q d * balValue (2*d.val) N g + (1-q d)*balValue (-(2*d.val)) N g ∂μ := by
  have hi (i : BalCallIndex N) : Integrable (balCallMix q N i) μ := by
    apply Integrable.of_mem_Icc 0 1 _ (ae_of_all _ (balCallMix_range q hq N i))
    have hc := (continuous_balCallWeight N i).measurable
    exact ((hm.mul (hc.comp (by fun_prop : Measurable (fun d : Gap => 2*d.val)))).add
      ((measurable_const.sub hm).mul
        (hc.comp (by fun_prop : Measurable (fun d : Gap => -(2*d.val)))))).aemeasurable
  have hw (i : BalCallIndex N) : 0 ≤ ∫ d, balCallMix q N i d ∂μ :=
    integral_nonneg fun d => (balCallMix_range q hq N i d).1
  have hx := integrable_finsetSum_measure.mp (balCallLaw_integrable μ q N g)
  unfold balCallLaw
  rw [integral_finsetSum_measure hx]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (hw _)]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => (hi i).mul_const (g (balCallPoint N i)))]
  apply integral_congr_ae
  filter_upwards [] with d
  simp only [balCallMix,add_mul,mul_assoc,sum_add_distrib,← mul_sum,balCallWeight_sum]

include hm hq in
theorem balCallLaw_probability (N : ℕ) : IsProbabilityMeasure (balCallLaw μ q N) := by
  have he := balCallLaw_expectation μ q hm hq N (fun _ => 1)
  simp only [balValue_one,mul_one,add_sub_cancel,integral_const,probReal_univ,smul_eq_mul] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

/-- Full cost-score reflection under the fair sign kernel. -/
theorem balCallLaw_symm (N : ℕ) :
    (balCallLaw μ (fun _ => 1/2) N).map (fun a => (a.1,-a.2)) =
      balCallLaw μ (fun _ => 1/2) N := by
  let f : Gap → ℝ := fun _ => 1/2
  have hf : Measurable f := measurable_const
  have hb : ∀ d, f d ∈ Icc (0:ℝ) 1 := by intro d; norm_num [f]
  let _ := balCallLaw_probability μ f hf hb N
  have hs : Measurable (fun a : ℝ × ℝ => (a.1,-a.2)) := by fun_prop
  ext s h
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← integral_indicator_one h,← integral_indicator_one h,
    integral_map (f := s.indicator (1 : ℝ × ℝ → ℝ)) hs.aemeasurable
      (measurable_one.indicator h).aestronglyMeasurable,
    balCallLaw_expectation μ f hf hb,balCallLaw_expectation μ f hf hb]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  simp only [f,balValue_neg,neg_neg,Prod.mk.eta]
  ring

private theorem balValue_clipped {N : ℕ} (hN : 0 < N) (x : ℝ) (g : ℝ → ℝ) :
    balValue x N (fun a => g (heatCallCost N a)) = balValue x N (fun a => g a.1) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have e (k : ℝ) (h : 1 ≤ k) (h' : k ≤ N) (y : ℝ) : heatCallCost N (k,y) = k := by
    simp only [heatCallCost,min_eq_right h',max_eq_right h]
  simp only [balValue,e N hn le_rfl]
  congr 1
  refine sum_congr rfl fun n h => ?_
  have h₀ : (1:ℝ) ≤ n+1 := by simp
  have h₁ : (n:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp h
  simp only [e _ h₀ h₁]

include hm hq

/-- An even score test, with arbitrary dependence on cost, has an expectation
independent of the unknown sign kernel. -/
theorem balCallLaw_even (N : ℕ) (g : ℝ × ℝ → ℝ)
    (hg : ∀ a : ℝ × ℝ, g (a.1,-a.2) = g a) :
    (∫ a, g a ∂balCallLaw μ q N) = ∫ d, balValue (2*d.val) N g ∂μ := by
  rw [balCallLaw_expectation μ q hm hq N g]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  dsimp only
  rw [balValue_neg,show (fun a : ℝ × ℝ => g (a.1,-a.2)) = g from funext hg]
  ring

/-- Integrated moment formulas for completed calls. The survivor term
in the second moment appears because the cap also pays the current score. -/
theorem balCall_moments {N : ℕ} (hN : 0 < N) :
    let P := balCallLaw μ q N
    IsProbabilityMeasure P ∧ MemLp heatCallScore 2 P ∧
    Integrable (fun x => heatCallScore x ^ 4) P ∧
    (∫ x, heatCallCost N x ∂P) = (∫ d : Gap, ∑ n ∈ range N, balG (2*d.val) n ∂μ) ∧
    (∫ x, heatCallCost N x ^ 2 ∂P) =
      (∫ d : Gap, ∑ n ∈ range N, ((2*n:ℝ)+1)*balG (2*d.val) n ∂μ) ∧
    (∫ x, heatCallScore x ∂P) =
      (∫ d : Gap, (2*q d-1)*((2*d.val)*(∑ n ∈ range N, balG (2*d.val) n)/4) ∂μ) ∧
    (∫ x, heatCallScore x ^ 2 ∂P) =
      (∫ d : Gap, (3*(∑ n ∈ range N, balG (2*d.val) n)-4*N*balG (2*d.val) N)/16 ∂μ) ∧
    (∫ x, heatCallScore x ^ 4 ∂P) =
      (∫ d : Gap, balValue (2*d.val) N (fun a => a.2 ^ 4) ∂μ) := by
  intro P
  refine ⟨balCallLaw_probability μ q hm hq N,?_,balCallLaw_integrable μ q N _,?_,?_,?_,?_,?_⟩
  · exact (memLp_two_iff_integrable_sq measurable_heatCallScore.aestronglyMeasurable).mpr
      (balCallLaw_integrable μ q N _)
  · apply (balCallLaw_even μ q hm hq N (heatCallCost N) (fun _ => rfl)).trans
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    exact (balValue_clipped hN (2*d.val) id).trans (balValue_cost _ _)
  · apply (balCallLaw_even μ q hm hq N (fun a => heatCallCost N a ^ 2) (fun _ => rfl)).trans
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    exact (balValue_clipped hN (2*d.val) (fun t => t^2)).trans (balValue_cost_sq _ _)
  · apply (balCallLaw_expectation μ q hm hq N (fun a => a.2)).trans
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [balValue_score,balG_neg]
    ring
  · apply (balCallLaw_even μ q hm hq N (fun a => a.2^2) (fun _ => neg_sq _)).trans
    exact integral_congr_ae (ae_of_all _ fun d => balValue_second _ _)
  · exact balCallLaw_even μ q hm hq N (fun a => a.2^4) (by intro a; dsimp; ring)

end ThresholdHC.SharpConstants
end

/-! Squared risk of the completed and clipped balance average at a real budget. -/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open ThresholdHC.Tier6 (Gap signMean)

def balanceRiskSq (μ : Measure Gap) (q : Gap → ℝ) (B : ℝ) : ℝ :=
  let b := ⌊B⌋₊
  let N := (b+10) / 15
  let K := completedCount (heatCallCost N) b
  let avg := fun ω => (∑ j ∈ range (K ω), heatCallScore (ω j)) / (K ω : ℝ)
  ∫ ω, (max 0 (min 1 (avg ω + 1/2)) - signMean μ q) ^ 2
    ∂Measure.infinitePi (fun _ : ℕ => balCallLaw μ q N)

end ThresholdHC.SharpConstants
end
