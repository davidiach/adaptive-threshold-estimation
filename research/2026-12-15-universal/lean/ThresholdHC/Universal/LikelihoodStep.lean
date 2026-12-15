import ThresholdHC.Universal.LikelihoodLocal
import Mathlib.Tactic.FieldSimp

/-!
# From a surviving call to the likelihood recurrence

The second moment input is unnormalized. Its proof uses the ratio of
consecutive binomial squares and is separated from the history argument.
-/
noncomputable section
namespace ThresholdHC.Universal.Likelihood
open Finset

def Second (r H : ℝ) : Prop :=
  ∀ n : ℕ, ∑ k ∈ range (n+1), mass n k * (word r n k ^ 2 - H) ≤ 0

def joint (r P Q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), mass n k * (P*Q*(word r n k * word (-r) n k))

private theorem sum_reflected (r : ℝ) (n : ℕ) (f : Test) :
    ∑ k ∈ range (n+1), mass n k * f (word (-r) n k) (word r n k) =
    ∑ k ∈ range (n+1), mass n k * f (word r n k) (word (-r) n k) := by
  rw [← sum_range_reflect _ (n+1)]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [Nat.add_sub_cancel, mass, Nat.choose_symm h, word, Nat.sub_sub_self h,
    sub_neg_eq_add, ← sub_eq_add_neg, mul_comm ((1-r)^(n-k)), mul_comm ((1+r)^(n-k))]

private theorem paired_sum_le {r : ℝ} (hr : r^2 < 1) (n : ℕ) (f g : Test)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → x*y ≤ 1 → f x y + f y x ≤ g x y + g y x) :
    ∑ k ∈ range (n+1), mass n k * f (word r n k) (word (-r) n k) ≤
    ∑ k ∈ range (n+1), mass n k * g (word r n k) (word (-r) n k) := by
  have hh :
      ∑ k ∈ range (n+1), mass n k *
        (f (word r n k) (word (-r) n k) + f (word (-r) n k) (word r n k)) ≤
      ∑ k ∈ range (n+1), mass n k *
        (g (word r n k) (word (-r) n k) + g (word (-r) n k) (word r n k)) := by
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (mass_nonneg n k)
    exact h _ _ (word_nonneg hr _ _) (word_nonneg (by rw [neg_sq]; exact hr) _ _)
      (word_product_le hr (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [mul_add, sum_add_distrib, sum_reflected r n f, sum_reflected r n g] at hh
  linarith only [hh]

theorem joint_le {r P Q : ℝ} (hr : r^2 < 1) (hp : 0 ≤ P) (hq : 0 ≤ Q) (n : ℕ) :
    joint r P Q n ≤ now r P Q n cross := by
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (mass_nonneg n k)
  exact cross_le hp hq (word_nonneg hr _ _) (word_nonneg (by rw [neg_sq]; exact hr) _ _)
    (word_product_le hr (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem later_cross (r P Q : ℝ) (n : ℕ) :
    later r P Q n cross = now r P Q n cross - scale r * joint r P Q n := by
  unfold later now joint
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (scale r), ← mul_sub]
  exact congrArg (mass n k * ·) (cross_eq _ _ _ _ _)

theorem later_center {r P Q H : ℝ} (hr : r^2 < 1) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hH : 1 ≤ H) (hH' : H ≤ 82) (hs : Second r H) (n : ℕ) :
    later r P Q n center ≤
    (1+50*H/41 * scale r) * now r P Q n center +
      H * scale r * ((3*now r P Q n cross + joint r P Q n)/4) := by
  have hh := paired_sum_le hr n (afterFlip r P Q center) (allowance r P Q H)
    (fun _ _ hx hy ht => local_bound hp hq hx hy ht hH)
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (scale_nonneg r) (corr_nonneg hH' hp hq)) (hs n)
  refine hh.trans ?_
  refine le_trans ?_ (add_le_of_nonpos_right hc)
  apply le_of_eq
  unfold allowance now joint beforeFlip
  simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Average the single-call estimate over all possible histories at the
start of the active call. The same mixture weights are used on both sides. -/
theorem BalanceStep.moments {r H : ℝ} {μ ν : Law} (step : BalanceStep r μ ν)
    (hr : r^2 < 1) (hH : 1 ≤ H) (hH' : H ≤ 82) (hs : Second r H) :
    ∃ E : ℝ, 0 ≤ E ∧
      ν cross = (1-scale r)*μ cross + scale r * E ∧
      ν center ≤ (1+50*H/41*scale r)*μ center + H*scale r*(μ cross-E/4) := by
  obtain ⟨ι,s,w,P,Q,n,hw,ha,hb⟩ := step
  let J := ∑ i ∈ s, w i * joint r (P i) (Q i) (n i)
  refine ⟨μ cross-J, ?_, ?_, ?_⟩
  · rw [ha]
    exact sub_nonneg.mpr (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left
        (joint_le hr (hw i hi).2.1 (hw i hi).2.2 _) (hw i hi).1)
  · rw [show (1-scale r)*μ cross + scale r * (μ cross-J) = μ cross - scale r * J by ring]
    unfold J
    rw [hb,ha,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [later_cross]
    ring
  · rw [show μ cross - (μ cross-J)/4 = (3*μ cross + J)/4 by ring, ha,ha,hb]
    unfold J
    simp only [div_eq_mul_inv, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hw',hp,hq⟩ := hw i hi
    refine le_trans (mul_le_mul_of_nonneg_left (later_center hr hp hq hH hH' hs _) hw') ?_
    exact le_of_eq (by ring)

theorem BalanceStep.normalized {r : ℝ} {μ ν : Law} (step : BalanceStep r μ ν) :
    ν (fun _ _ => 1) = μ (fun _ _ => 1) ∧
    ν (fun x _ => x) = μ (fun x _ => x) ∧
    ν (fun _ y => y) = μ (fun _ y => y) := by
  obtain ⟨ι,s,w,P,Q,n,_,ha,hb⟩ := step
  refine ⟨?_,?_,?_⟩ <;> rw [ha,hb] <;> refine sum_congr rfl (fun i _ => ?_) <;>
    apply congrArg (w i * ·) <;> unfold now later <;>
    refine sum_congr rfl (fun k _ => ?_) <;> unfold mix <;> ring

end ThresholdHC.Universal.Likelihood
