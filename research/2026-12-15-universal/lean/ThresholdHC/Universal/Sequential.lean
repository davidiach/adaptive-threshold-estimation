import ThresholdHC.Universal.Renewal

/-!
# Retained calls on a finite independent tape

A tape is a list of complete call outcomes. The first call whose cost
would exceed the remaining budget ends the retained prefix. The unused
suffix, including that call, contributes neither cost nor score. This
describes the law of the retained data at the call level.
-/

namespace ThresholdHC.Universal.Renewal.Law
open Finset
noncomputable section

variable {α : Type} [Fintype α] (P : Law α) (z : α → ℝ)

/-- Sequential processing, returning the retained count, cost and score sum. -/
def retain : ℕ → List α → ℕ × State
  | _, [] => (0, 0)
  | t, a :: xs =>
    if P.c a ≤ t then
      let r := retain (t - P.c a) xs
      (r.1 + 1, P.step z a + r.2)
    else (0, 0)

/-- Expectation for a list of k independent calls, including any unused suffix. -/
def draw : ℕ → (List α → ℝ) → ℝ
  | 0, f => f []
  | k+1, f => ∑ a, P.p a * draw k (fun xs => f (a :: xs))

theorem draw_const (k : ℕ) (r : ℝ) : P.draw k (fun _ => r) = r := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [draw, ih, ← sum_mul, P.total, one_mul]

/-- Every input list yields a feasible prefix. When there is another
call on the tape, that next call would exceed the budget. -/
theorem retain_feasible (t : ℕ) (xs : List α) :
    let r := P.retain z t xs
    r.1 ≤ r.2.1 ∧ r.2.1 ≤ t ∧ r.1 ≤ xs.length ∧
      (r.1 < xs.length → ∃ a, xs[r.1]? = some a ∧ t < r.2.1 + P.c a) := by
  induction xs generalizing t with
  | nil => simp [retain]
  | cons a xs ih =>
    by_cases h : P.c a ≤ t
    · obtain ⟨hl,hu,hlen,hnext⟩ := ih (t-P.c a)
      have := P.pos a
      simp only [retain, ite_eq_left h, List.length_cons, Prod.fst_add, step,
        List.getElem?_cons_succ]
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro hk
      obtain ⟨b,hb,hb'⟩ := hnext (by omega)
      exact ⟨b,hb,by omega⟩
    · simp [retain, h, Nat.lt_of_not_ge h]

/-- The state consists of the sums of exactly the calls in the retained prefix. -/
theorem retain_prefix (t : ℕ) (xs : List α) :
    let r := P.retain z t xs
    r.2 = ((xs.take r.1).map (P.step z)).sum := by
  induction xs generalizing t with
  | nil => simp [retain]
  | cons a xs ih =>
    by_cases h : P.c a ≤ t
    · simp only [retain, ite_eq_left h, List.take_succ_cons, List.map_cons, List.sum_cons]
      exact congrArg (P.step z a + ·) (ih (t - P.c a))
    · simp [retain, h]

/-- With more tape entries than budget units, exhaustion of the tape
cannot determine the answer. -/
theorem retain_overflow {t : ℕ} {xs : List α} (h : t < xs.length) :
    let r := P.retain z t xs
    ∃ a, xs[r.1]? = some a ∧ t < r.2.1 + P.c a := by
  obtain ⟨hl,hu,_,hn⟩ := P.retain_feasible z t xs
  exact hn ((hl.trans hu).trans_lt h)

/-- The first-call recursion includes the possibility that no call fits. -/
theorem completed_cons (t k : ℕ) (f : ℕ → State → ℝ) :
    P.completed z t (k+1) f =
      ∑ a, P.p a * if P.c a ≤ t then
        P.completed z (t-P.c a) k (fun n u => f (n+1) (P.step z a + u))
      else f 0 0 := by
  have stop : f 0 0 * P.tail t (0 : State).1 = ∑ a, P.p a * if P.c a ≤ t then 0 else f 0 0 := by
    change f 0 0 * P.tail t 0 = _
    rw [tail, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : P.c a ≤ t
    · simp [h, not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h, mul_comm]
  rw [completed, sum_range_succ']
  simp only [run]
  rw [sum_comm, stop, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P.c a ≤ t
  · simp only [ite_eq_left h, mul_zero, add_zero, completed, mul_sum, Prod.fst_add,
      step, P.tail_shift h]
  · have hz (s : ℕ) : P.tail t (P.c a + s) = 0 := by
      refine sum_eq_zero fun b _ => ?_
      rw [ite_eq_right (by omega), mul_zero]
    simp only [ite_eq_right h, Prod.fst_add, step, hz, mul_zero, P.run_const,
      sum_const_zero, zero_add]

/-- The renewal sum is exactly the expectation of the sequential rule
for every test of the retained count, cost and total score. -/
theorem completed_eq_retain {t k : ℕ} (ht : t < k) (f : ℕ → State → ℝ) :
    P.completed z t k f =
      P.draw k (fun xs => f (P.retain z t xs).1 (P.retain z t xs).2) := by
  induction k generalizing t f with
  | zero => omega
  | succ k ih =>
    rw [P.completed_cons, draw]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : P.c a ≤ t
    · have hp := P.pos a
      have hk : t - P.c a < k := by omega
      simp only [ite_eq_left h, retain, ih hk]
    · simp only [ite_eq_right h, retain, P.draw_const]

end
end ThresholdHC.Universal.Renewal.Law
