import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform minorization for bounded renewal intervals

For a capped survival function whose successive ratios increase up to
the cap and are dominated by the fair balance ratios, renewal at any
time has probability at least 0.63 divided by mean work. A separate
bound controls the age in stationarity. Both use finite sums.
-/

noncomputable section
namespace ThresholdHC.Universal.Renewal
open Finset

/-- Conditions on the survival function p i = Pr(C > i). -/
structure Regular (N : ℕ) (p : ℕ → ℝ) : Prop where
  zero : p 0 = 1
  pos : ∀ i < N, 0 < p i
  cut : ∀ i, N ≤ i → p i = 0
  decreasing : ∀ i, p (i+1) ≤ p i
  ratio : ∀ i : ℕ, (2*i+2:ℝ) * p (i+1) ≤ (2*i+1:ℝ) * p i
  convex : ∀ i j, i ≤ j → j+1 < N → p (i+1)*p j ≤ p (j+1)*p i

namespace Regular
variable {N : ℕ} {p : ℕ → ℝ} (h : Regular N p)

include h in
theorem stationary :
    ∑ i ∈ range N, (i:ℝ)*p i ≤ ((N:ℝ)-1)/3 * (∑ i ∈ range N, p i) := by
  have aux (n : ℕ) : 2*(n:ℝ)*p n ≤ ∑ i ∈ range n, p i ∧
      ∑ i ∈ range n, (i:ℝ)*p i ≤ ((n:ℝ)-1)/3 * (∑ i ∈ range n, p i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      push_cast
      constructor
      · linarith only [ih.1, h.ratio n]
      · linarith only [ih.1, ih.2]
  exact (aux N).2

private def b : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*n+1:ℝ) * b n / (2*n+2:ℝ)

private theorem bstep (n : ℕ) : (2*n+2:ℝ)*b (n+1) = (2*n+1:ℝ)*b n := by
  rw [b, mul_div_cancel₀ _ (show (2*n+2:ℝ) ≠ 0 by positivity)]

private theorem bpos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => simp [b]
  | succ n ih => rw [b]; positivity

private theorem banti : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+2 by positivity)
  linarith only [bstep n, bpos n]

private theorem bsum (n : ℕ) : ∑ i ∈ range (n+1), b i = (2*n+1:ℝ) * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    linarith only [bstep n]

/-- From n = 2 onward even (2n + 1/2) b_n² exceeds 0.63. -/
private theorem bminor (n : ℕ) : (0.63:ℝ) ≤ (2*n+1:ℝ)*b n^2 := by
  have aux (j : ℕ) : (0.63:ℝ) ≤ (2*(j+2:ℝ)+1/2) * b (j+2)^2 := by
    induction j with
    | zero => norm_num [b]
    | succ j ih =>
      push_cast
      let x : ℝ := j+2
      have hh := bstep (j+2)
      push_cast at hh
      apply ih.trans
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*x+2)^2 by unfold x; positivity)
      unfold x
      have hh₂ := congrArg (fun z : ℝ => z^2) hh
      linear_combination -(2*((j:ℝ)+1+2)+1/2) * hh₂ + (1/2)*sq_nonneg (b (j+2))
  match n with
  | 0 => norm_num [b]
  | 1 => norm_num [b]
  | j+2 =>
    push_cast
    linarith only [aux j, sq_nonneg (b (j+2))]

private def conv (f g : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), f i * g (n-i)

private theorem comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun i => f i * g (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hi', mul_comm]

private theorem assoc (f g l : ℕ → ℝ) (n : ℕ) : conv (conv f g) l n = conv f (conv g l) n := by
  let F (i j : ℕ) := f i * g j * l (n-(i+j))
  calc
    _ = ∑ m ∈ range (n+1), ∑ i ∈ range (m+1), F i (m-i) := by
      unfold conv
      apply sum_congr rfl
      intro m _
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      unfold F
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by
      rw [sum_range_diag_flip]
      unfold conv
      apply sum_congr rfl
      intro i hi
      rw [mul_sum, show n+1-i=n-i+1 by have := mem_range.mp hi; omega]
      apply sum_congr rfl
      intro j _
      unfold F
      rw [Nat.sub_sub, mul_assoc]

private theorem bsymm (n : ℕ) :
    ∑ i ∈ range (n+1), 2*(i:ℝ)*b i*b (n-i) = (n:ℝ) * conv b b n := by
  let f (i : ℕ) := (i:ℝ)*b i*b (n-i)
  calc
    _ = ∑ i ∈ range (n+1), (f i + f (n+1-1-i)) := by
      rw [sum_add_distrib, sum_range_reflect f, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold f
      ring
    _ = _ := by
      unfold conv
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold f
      rw [Nat.add_sub_cancel, Nat.sub_sub_self hi', Nat.cast_sub hi']
      ring

private theorem bsquare (n : ℕ) : conv b b n = 1 := by
  induction n with
  | zero => simp [conv,b]
  | succ n ih =>
    apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [← bsymm, sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_add_right]
    calc
      _ = ∑ i ∈ range (n+1), (2*(i:ℝ)*b i*b (n-i) + b i*b (n-i)) := by
        apply sum_congr rfl
        intro i _
        linear_combination b (n-i) * bstep i
      _ = _ := by
        rw [sum_add_distrib, bsymm]
        change (n:ℝ) * conv b b n + conv b b n = _
        rw [ih]
        ring

/- The fair survival sequence b is the convolution of p with
nonnegative coefficients up to, but excluding, the cap. -/
include h in
private theorem quotient (n : ℕ) (hn : n < N) :
    ∃ q : ℕ → ℝ, ∀ i ≤ n, 0 ≤ q i ∧ conv q p i = b i := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    simp [conv, b, h.zero]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    let t := ∑ i ∈ range (n+1), q i * p (n+1-i)
    have h₁ : t * p n ≤ b n * p (n+1) := by
      rw [← (hq n le_rfl).2]
      unfold t conv
      rw [sum_mul, sum_mul]
      apply sum_le_sum
      intro i hi
      have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [show n+1-i=n-i+1 by omega, mul_assoc, mul_assoc (q i) (p (n-i)),
        mul_comm (p (n-i)) (p (n+1))]
      exact mul_le_mul_of_nonneg_left (h.convex _ _ (by omega) hn) (hq i hi').1
    have h₂ : b n * p (n+1) ≤ b (n+1) * p n := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+2 by positivity)
      have hb := bpos n
      linear_combination b n * h.ratio n - p n * bstep n
    have ht := le_of_mul_le_mul_right (h₁.trans h₂) (h.pos n (by omega))
    let g (i : ℕ) := if i = n+1 then b (n+1)-t else q i
    have he (i : ℕ) (hi : i ≤ n) : g i = q i := ite_eq_right (by omega)
    refine ⟨g, ?_⟩
    intro j hj
    by_cases hjn : j = n+1
    · subst j
      have hg : g (n+1) = b (n+1)-t := ite_eq_left rfl
      refine ⟨hg.symm ▸ sub_nonneg.mpr ht, ?_⟩
      unfold conv
      rw [sum_range_succ, hg, Nat.sub_self, h.zero, mul_one]
      have heq : ∑ i ∈ range (n+1), g i * p (n+1-i) = t := by
        apply sum_congr rfl
        intro i hi
        rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]
      rw [heq]
      ring
    · have hj' : j ≤ n := by omega
      refine ⟨(he j hj').symm ▸ (hq j hj').1, ?_⟩
      rw [← (hq j hj').2]
      apply sum_congr rfl
      intro i hi
      rw [he i ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj')]

private theorem unique {u v : ℕ → ℝ} (h₀ : p 0 = 1) (n : ℕ)
    (huv : ∀ i ≤ n, conv u p i = conv v p i) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := huv n le_rfl
    unfold conv at e
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, h₀, mul_one, mul_one] at e
    have hsum : ∑ i ∈ range n, u i * p (n-i) = ∑ i ∈ range n, v i * p (n-i) := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (fun j hj => huv j (hj.trans (mem_range.mp hi).le))]
    rw [hsum] at e
    exact add_left_cancel e

include h in
private theorem before {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, (∑ i ∈ range (n+1), p i * u (n-i)) = 1) (n : ℕ) (hn : n < N) :
    0.63 ≤ u n * (∑ i ∈ range N, p i) := by
  obtain ⟨q,hq⟩ := h.quotient n hn
  have eu : u n = conv q b n := by
    rw [comm q b]
    apply unique h.zero
    intro i hi
    rw [comm u p, assoc]
    change (∑ j ∈ range (i+1), p j * u (i-j)) = _
    rw [hu, ← bsquare i]
    apply sum_congr rfl
    intro j _
    rw [(hq (i-j) (by omega)).2]
  have hl : b n * ∑ i ∈ range (n+1), q i ≤ u n := by
    rw [eu, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (b n)]
    exact mul_le_mul_of_nonneg_left (banti (Nat.sub_le _ _))
      (hq i (Nat.le_of_lt_succ (mem_range.mp hi))).1
  have hc : ∑ i ∈ range (n+1), b i ≤
      (∑ i ∈ range (n+1), q i) * (∑ i ∈ range N, p i) := by
    calc
      _ = ∑ m ∈ range (n+1), ∑ i ∈ range (m+1), q i * p (m-i) := by
        exact sum_congr rfl (fun m hm => (hq m (Nat.le_of_lt_succ (mem_range.mp hm))).2.symm)
      _ ≤ _ := by
        rw [sum_range_diag_flip (n+1) (fun i j => q i * p j), sum_mul]
        apply sum_le_sum
        intro i hi
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (hq i (Nat.le_of_lt_succ (mem_range.mp hi))).1
        apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        exact fun k hk _ => (h.pos k (mem_range.mp hk)).le
  have hw : 0 ≤ ∑ i ∈ range N, p i := sum_nonneg (fun i hi => (h.pos i (mem_range.mp hi)).le)
  calc
    (0.63:ℝ) ≤ (2*n+1:ℝ)*b n^2 := bminor n
    _ = b n * ∑ i ∈ range (n+1), b i := by rw [bsum]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hc (bpos n).le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl hw)

include h in
/-- Uniform minorization for a renewal process. The hypothesis on u
partitions each path by its most recent renewal time. -/
theorem renewal_lower {u : ℕ → ℝ}
    (hu : ∀ n : ℕ, (∑ i ∈ range (n+1), p i * u (n-i)) = 1) (n : ℕ) :
    0.63 ≤ u n * (∑ i ∈ range N, p i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact h.before hu n hn
    cases n with
    | zero => linarith only [h.zero, h.cut 0 (le_of_not_gt hn)]
    | succ n =>
      have hw : ∑ i ∈ range (n+1), (p i-p (i+1)) = 1 := by
        have ht := sum_range_sub p (n+1)
        rw [sum_sub_distrib, h.cut _ (le_of_not_gt hn), h.zero] at ht
        rw [sum_sub_distrib]
        linarith only [ht]
      have he : u (n+1) = ∑ i ∈ range (n+1), (p i - p (i+1))*u (n-i) := by
        have hh := hu (n+1)
        rw [sum_range_succ', h.zero, Nat.sub_zero, one_mul] at hh
        simp only [Nat.add_sub_add_right] at hh
        simp only [sub_mul, sum_sub_distrib, hu]
        linarith only [hh]
      calc
        (0.63:ℝ) = (∑ i ∈ range (n+1), (p i-p (i+1))) * 0.63 := by rw [hw, one_mul]
        _ ≤ _ := by
          rw [he, sum_mul, sum_mul]
          apply sum_le_sum
          intro i _
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih (n-i) (by omega)) (sub_nonneg.mpr (h.decreasing i))

end Regular
end ThresholdHC.Universal.Renewal
end
