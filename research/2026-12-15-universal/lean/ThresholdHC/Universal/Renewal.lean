import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size bias and retained means for bounded renewal intervals

Each draw has a strictly positive integer cost and a real score. They may
be dependent. All expectations below are finite sums over independent
calls, including the first call which would not fit in the budget.
-/
namespace ThresholdHC.Universal.Renewal

open Finset
noncomputable section

/-- Atom masses and costs of a finite call law. -/
structure Law (α : Type) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  c : α → ℕ
  pos : ∀ a, 0 < c a

/-- Cumulative cost and sum of scores. -/
abbrev State := ℕ × ℝ

namespace Law
variable {α : Type} [Fintype α] (P : Law α)

def step (z : α → ℝ) (a : α) : State := (P.c a, z a)

def run (z : α → ℝ) : ℕ → (State → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => ∑ a, P.p a * run z n (fun u => f (P.step z a + u))

def mean (z : α → ℝ) := ∑ a, P.p a * z a

def cost := P.mean (fun a => P.c a)

def tail (t s : ℕ) : ℝ :=
  ∑ a, P.p a * if s ≤ t ∧ t < s + P.c a then 1 else 0

/-- Sum over exactly n completed calls, for n in [0,k). The cutoff k is
chosen strictly larger than t in the normalized law. -/
def completed (z : α → ℝ) (t k : ℕ) (f : ℕ → State → ℝ) : ℝ :=
  ∑ n ∈ range k, P.run z n (fun u => f n u * P.tail t u.1)

theorem one_le_cost : 1 ≤ P.cost := by
  calc
    1 = ∑ a, P.p a := P.total.symm
    _ ≤ P.cost := sum_le_sum fun a _ => le_mul_of_one_le_right (P.nonneg a)
      (by exact_mod_cast P.pos a : (1:ℝ) ≤ P.c a)

theorem cost_pos : 0 < P.cost := lt_of_lt_of_le zero_lt_one P.one_le_cost

theorem cost_le {N : ℕ} (h : ∀ a, P.c a ≤ N) : P.cost ≤ (N:ℝ) := by
  calc
    P.cost ≤ ∑ a, P.p a * (N:ℝ) := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (by exact Nat.cast_le.mpr (h a)) (P.nonneg a)
    _ = _ := by rw [← sum_mul, P.total, one_mul]

variable (z : α → ℝ)

theorem run_mono (n : ℕ) {f g : State → ℝ}
    (h : ∀ u, n ≤ u.1 → f u ≤ g u) : P.run z n f ≤ P.run z n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [run, run]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih ?_) (P.nonneg a)
    intro u hu
    apply h
    change n+1 ≤ P.c a + u.1
    have := P.pos a
    omega

theorem run_congr (n : ℕ) {f g : State → ℝ}
    (h : ∀ u, n ≤ u.1 → f u = g u) : P.run z n f = P.run z n g :=
  le_antisymm (P.run_mono z n fun u hu => (h u hu).le) (P.run_mono z n fun u hu => (h u hu).ge)

theorem run_const (n : ℕ) (r : ℝ) : P.run z n (fun _ => r) = r := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, ← sum_mul, P.total, one_mul]

theorem run_add (n : ℕ) (f g : State → ℝ) :
    P.run z n (fun u => f u + g u) = P.run z n f + P.run z n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [run, run, run, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_add, ← ih]

theorem run_mul (n : ℕ) (r : ℝ) (f : State → ℝ) :
    P.run z n (fun u => r * f u) = r * P.run z n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [run, run, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_left_comm r, ← ih]

theorem run_sub (n : ℕ) (f g : State → ℝ) :
    P.run z n (fun u => f u - g u) = P.run z n f - P.run z n g := by
  simp only [sub_eq_add_neg, ← neg_one_mul (g _)]
  rw [P.run_add, P.run_mul, neg_one_mul]

private theorem run_last (n : ℕ) (f : State → ℝ) :
    P.run z (n+1) f = P.run z n (fun u => ∑ a, P.p a * f (u + P.step z a)) := by
  induction n generalizing f with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    conv => rhs; rw [run]
    refine sum_congr rfl fun a _ => ?_
    rw [ih]
    simp only [add_assoc]

/-- Exchangeability of the first call with every one of n+1 calls,
derived by interchanging two finite sums. -/
theorem first (n : ℕ) (w g : State → ℝ) (hw : ∀ x y, w (x+y) = w x + w y) :
    P.run z (n+1) (fun u => w u * g u) =
      (n+1:ℝ) * ∑ a, P.p a * w (P.step z a) * P.run z n (fun u => g (P.step z a + u)) := by
  induction n generalizing g with
  | zero => simp [run, mul_assoc]
  | succ n ih =>
    let S := ∑ a, P.p a * w (P.step z a) * P.run z (n+1) (fun u => g (P.step z a + u))
    have part : ∑ a, P.p a * P.run z (n+1) (fun u => w u * g (P.step z a + u)) =
        (n+1:ℝ) * S := by
      simp only [ih (fun u => g (_ + u))]
      simp only [S, run, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      simp only [← add_assoc, add_comm (P.step z b) (P.step z a)]
      ring
    rw [run]
    calc
      _ = S + ∑ a, P.p a * P.run z (n+1) (fun u => w u * g (P.step z a + u)) := by
        unfold S
        rw [← sum_add_distrib]
        refine sum_congr rfl fun a _ => ?_
        simp only [hw, add_mul, mul_assoc]
        rw [P.run_add, P.run_mul, mul_add]
      _ = _ := by rw [part]; push_cast; dsimp [S]; ring

variable {N t : ℕ}

theorem tail_nonneg (t s : ℕ) : 0 ≤ P.tail t s :=
  sum_nonneg fun a _ => mul_nonneg (P.nonneg a) (by split <;> norm_num)

theorem tail_support (hN : ∀ a, P.c a ≤ N) {s : ℕ} (h : P.tail t s ≠ 0) :
    s ≤ t ∧ t < s+N := by
  by_contra hb
  apply h
  refine sum_eq_zero fun a _ => ?_
  have := hN a
  rw [ite_eq_right (by omega), mul_zero]

theorem tail_shift {d : ℕ} (hd : d ≤ t) (s : ℕ) : P.tail t (d+s) = P.tail (t-d) s := by
  unfold tail
  refine sum_congr rfl fun a _ => ?_
  rw [if_congr (show d+s ≤ t ∧ t < d+s+P.c a ↔ s ≤ t-d ∧ t-d < s+P.c a by omega) rfl rfl]

private theorem tail_diff (t s : ℕ) :
    P.tail t s = (if s ≤ t then (1:ℝ) else 0) -
        ∑ a, P.p a * if s + P.c a ≤ t then 1 else 0 := by
  have aux : (if s ≤ t then (1:ℝ) else 0) = ∑ a, P.p a * if s ≤ t then 1 else 0 := by
    rw [← sum_mul, P.total, one_mul]
  rw [aux, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> first | omega | ring

theorem normalized {k : ℕ} (ht : t < k) : P.completed z t k (fun _ _ => 1) = 1 := by
  let f : State → ℝ := fun u => if u.1 ≤ t then 1 else 0
  have eq (n : ℕ) : P.run z n (fun u => 1 * P.tail t u.1) =
      P.run z n f - P.run z (n+1) f := by
    rw [run_last, ← P.run_sub]
    refine P.run_congr z n fun u _ => ?_
    exact (one_mul _).trans (P.tail_diff t u.1)
  have last : P.run z k f = 0 := by
    rw [← P.run_const z k 0]
    refine P.run_congr z k fun u hu => ?_
    exact ite_eq_right (by omega)
  simp only [completed, eq, sum_range_sub', last, sub_zero]
  change (if (0:ℕ) ≤ t then (1:ℝ) else 0) = 1
  simp

theorem completed_mono {k : ℕ} (hN : ∀ a, P.c a ≤ N) (ht : N ≤ t)
    {f g : ℕ → State → ℝ}
    (h : ∀ n u, 1 ≤ n → n ≤ u.1 → u.1 ≤ t → t < u.1 + N → f n u ≤ g n u) :
    P.completed z t k f ≤ P.completed z t k g := by
  refine sum_le_sum fun n _ => ?_
  cases n with
  | zero =>
    have hz : P.tail t 0 = 0 := by
      by_contra hb
      have := (P.tail_support hN hb).2
      omega
    simp [run, hz]
  | succ n =>
    refine P.run_mono z _ fun u hu => ?_
    by_cases hz : P.tail t u.1 = 0
    · simp [hz]
    obtain ⟨hl, hh⟩ := P.tail_support hN hz
    exact mul_le_mul_of_nonneg_right (h _ _ (by omega) hu hl hh) (P.tail_nonneg _ _)

theorem completed_add (t k : ℕ) (f g : ℕ → State → ℝ) :
    P.completed z t k (fun n u => f n u + g n u) =
      P.completed z t k f + P.completed z t k g := by
  simp only [completed, add_mul, P.run_add, sum_add_distrib]

theorem completed_mul (t k : ℕ) (r : ℝ) (f : ℕ → State → ℝ) :
    P.completed z t k (fun n u => r * f n u) = r * P.completed z t k f := by
  unfold completed
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← P.run_mul]
  exact P.run_congr z _ fun u _ => mul_assoc _ _ _

theorem completed_const {k : ℕ} (h : t < k) (v : ℝ) :
    P.completed z t k (fun _ _ => v) = v := by
  have aux := P.completed_mul z t k v (fun _ _ => 1)
  simpa only [P.normalized z h, mul_one] using aux

theorem completed_sub (t k : ℕ) (f g : ℕ → State → ℝ) :
    P.completed z t k (fun n u => f n u - g n u) =
      P.completed z t k f - P.completed z t k g := by
  simp only [sub_eq_add_neg, ← neg_one_mul (g _ _)]
  rw [P.completed_add, P.completed_mul, neg_one_mul]

private theorem completed_pos_count (h : ∀ a, P.c a ≤ t) (k : ℕ) (f : ℕ → State → ℝ) :
    P.completed z t (k+1) f =
      ∑ n ∈ range k, P.run z (n+1) (fun u => f (n+1) u * P.tail t u.1) := by
  have hz : P.tail t 0 = 0 := by
    by_contra hb
    have := (P.tail_support h hb).2
    omega
  rw [completed, sum_range_succ']
  simp [run, hz]

/-- Condition on the first draw. Once it is fixed, the remaining calls
are governed by the ordinary renewal law with a reduced budget. -/
theorem completed_step (h : ∀ a, P.c a ≤ t) (k : ℕ) (f : ℕ → State → ℝ) :
    P.completed z t (k+1) f = ∑ a, P.p a * P.completed z (t-P.c a) k
      (fun n u => f (n+1) (P.step z a + u)) := by
  rw [P.completed_pos_count z h]
  simp only [completed, mul_sum, run]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun n _ => ?_
  simp only [Prod.fst_add, step, P.tail_shift (h a)]

theorem completed_first (h : ∀ a, P.c a ≤ t) (k : ℕ)
    (w : State → ℝ) (hw : ∀ x y, w (x+y) = w x + w y) (f : ℕ → State → ℝ) :
    P.completed z t (k+1) (fun n u => w u / n * f n u) =
      ∑ a, P.p a * w (P.step z a) * P.completed z (t-P.c a) k
        (fun n u => f (n+1) (P.step z a + u)) := by
  rw [P.completed_pos_count z h]
  simp only [completed, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun n _ => ?_
  let g : State → ℝ := fun u => f (n+1) u * P.tail t u.1
  have hn : (0:ℝ) < n+1 := by positivity
  calc
    _ = (n+1:ℝ)⁻¹ * P.run z (n+1) (fun u => w u * g u) := by
      rw [← P.run_mul]
      refine P.run_congr z _ fun u _ => ?_
      dsimp [g]
      push_cast
      ring
    _ = _ := by
      rw [P.first z n w g hw, inv_mul_cancel_left₀ hn.ne']
      refine sum_congr rfl fun a _ => ?_
      simp only [g, Prod.fst_add, step, P.tail_shift (h a)]

/-- Delayed law with the first call drawn in proportion to its cost.
Here k is the count cutoff on the ordinary part after the delay. -/
def delayed (t k : ℕ) (f : ℕ → State → ℝ) :=
  ∑ a, P.p a * P.c a / P.cost * P.completed z (t-P.c a) k
    (fun n u => f (n+1) (P.step z a + u))

theorem delayed_mul (t k : ℕ) (r : ℝ) (f : ℕ → State → ℝ) :
    P.delayed z t k (fun n u => r * f n u) = r * P.delayed z t k f := by
  unfold delayed
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm r, ← P.completed_mul z _ _ r]

theorem delayed_add (t k : ℕ) (f g : ℕ → State → ℝ) :
    P.delayed z t k (fun n u => f n u + g n u) =
      P.delayed z t k f + P.delayed z t k g := by
  unfold delayed
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← P.completed_add]

theorem delayed_const {k : ℕ} (ht : t ≤ k) (hk : 0 < k) (r : ℝ) :
    P.delayed z t k (fun _ _ => r) = r := by
  unfold delayed
  have aux (a : α) : t - P.c a < k := by have := P.pos a; omega
  simp only [P.completed_const z (aux _), div_eq_mul_inv, ← sum_mul]
  change P.cost * P.cost⁻¹ * r = r
  rw [mul_inv_cancel₀ P.cost_pos.ne', one_mul]

theorem unbiased (h : ∀ a, P.c a ≤ t) {k : ℕ} (ht : t ≤ k) :
    P.completed z t (k+1) (fun n u => u.2 / n) = P.mean z := by
  have htpos : 0 < t := by
    have := P.cost_pos.trans_le (P.cost_le h)
    exact_mod_cast this
  have same := P.completed_first z h k (fun u => u.2) (by intros; rfl) (fun _ _ => 1)
  have aux (a : α) : t - P.c a < k := by have := P.pos a; omega
  simpa only [mul_one, P.normalized z (aux _), step, mean] using same

/-- Reciprocal count identity (3). The retained cost u.1 is t minus
the age of the delayed process at t. -/
theorem reciprocal (h : ∀ a, P.c a ≤ t) (k : ℕ) :
    P.completed z t (k+1) (fun n _ => (n:ℝ)⁻¹) =
      P.cost * P.delayed z t k (fun _ u => (u.1:ℝ)⁻¹) := by
  let w : State → ℝ := fun u => u.1
  have hw : ∀ x y, w (x+y) = w x + w y := by
    intros; simp only [w, Prod.fst_add, Nat.cast_add]
  have same := P.completed_first z h k w hw (fun _ u => (u.1:ℝ)⁻¹)
  calc
    _ = P.completed z t (k+1) (fun n u => w u / n * (u.1:ℝ)⁻¹) := by
      have eq (n : ℕ) (u : State) (hn : 1 ≤ n) (hu : n ≤ u.1) :
          (n:ℝ)⁻¹ = w u / n * (u.1:ℝ)⁻¹ := by
        have h1 : (0:ℝ) < n := by exact_mod_cast hn
        have h2 : (0:ℝ) < u.1 := by exact_mod_cast (hn.trans hu)
        dsimp [w]; field_simp
      apply le_antisymm
      · exact P.completed_mono z h le_rfl fun n u hn hu _ _ => (eq n u hn hu).le
      · exact P.completed_mono z h le_rfl fun n u hn hu _ _ => (eq n u hn hu).ge
    _ = _ := by
      rw [same, delayed, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have hc := P.cost_pos
      dsimp [w, step]
      field_simp

private theorem completed_mono_two {k : ℕ} (hN : ∀ a, P.c a ≤ N) (ht : 2*N ≤ t)
    {f g : ℕ → State → ℝ}
    (h : ∀ n u, 2 ≤ n → f n u ≤ g n u) :
    P.completed z t k f ≤ P.completed z t k g := by
  refine sum_le_sum fun n _ => ?_
  rcases n with _ | _ | n
  · have hz : P.tail t 0 = 0 := by
      by_contra hb
      have := (P.tail_support hN hb).2
      omega
    simp [run, hz]
  · have hz (a : α) : P.tail t (P.c a) = 0 := by
      by_contra hb
      have := (P.tail_support hN hb).2
      have := hN a
      omega
    simp [run, step, hz]
  · exact P.run_mono z _ fun u _ => mul_le_mul_of_nonneg_right
      (h _ _ (by omega)) (P.tail_nonneg _ _)

private def extra (n : ℕ) (u : State) := (u.2 - n * P.mean z) / (n - 1 : ℝ)

/-- After the initial call is removed the centered sum has zero mean,
apart from the contribution of the initial score itself. -/
private theorem extra_shift (h : ∀ a, P.c a ≤ t) {k : ℕ} (ht : t ≤ k) (a : α) :
    P.completed z t (k+1) (fun n u => P.extra z (n+1) (P.step z a + u)) =
      (z a - P.mean z) * P.completed z t (k+1) (fun n _ => (n:ℝ)⁻¹) := by
  have eq (n : ℕ) (u : State) (hn : 1 ≤ n) :
      P.extra z (n+1) (P.step z a + u) =
        (z a - P.mean z) * (n:ℝ)⁻¹ + (u.2 / n - P.mean z) := by
    have hpos : (0:ℝ) < n := by exact_mod_cast hn
    simp only [extra, step, Prod.snd_add, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    ring
  calc
    _ = P.completed z t (k+1)
        (fun n u => (z a - P.mean z) * (n:ℝ)⁻¹ + (u.2 / n - P.mean z)) := by
      apply le_antisymm
      · exact P.completed_mono z h le_rfl fun n u hn _ _ _ => (eq n u hn).le
      · exact P.completed_mono z h le_rfl fun n u hn _ _ _ => (eq n u hn).ge
    _ = _ := by
      rw [P.completed_add, P.completed_mul, P.completed_sub, P.unbiased z h ht,
        P.completed_const z (Nat.lt_succ_of_le ht), sub_self, add_zero]

/-- At least two calls fit. The variance is bounded by the squared
centered score of the first call divided by the remaining count.
Using n/(n-1) times the squared deviation is equivalent to subtracting
the average over ordered distinct pairs. -/
theorem variance (hN : ∀ a, P.c a ≤ N) (ht : 2*N ≤ t) {k : ℕ} (hk : t ≤ k+1) :
    P.completed z t (k+2) (fun n u => (u.2 / n - P.mean z)^2) ≤
      ∑ a, P.p a * (z a - P.mean z)^2 *
        P.completed z (t-P.c a) (k+1) (fun n _ => (n:ℝ)⁻¹) := by
  have h (a : α) : P.c a ≤ t := by have := hN a; omega
  calc
    _ ≤ P.completed z t (k+2) (fun n u =>
        u.2 / n * P.extra z n u - P.mean z * P.extra z n u) := by
      refine P.completed_mono_two z hN ht fun n u hn => ?_
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      have hn0 : (0:ℝ) < n := by linarith
      have hn1 : (0:ℝ) < n-1 := by linarith
      rw [← sub_mul]
      have hv : P.extra z n u = (u.2 / n - P.mean z) * (1 + 1 / (n-1 : ℝ)) := by
        unfold extra; field_simp; ring
      rw [hv, ← mul_assoc, ← sq]
      exact le_mul_of_one_le_right (sq_nonneg _) (by linarith [one_div_pos.mpr hn1])
    _ = _ := by
      rw [P.completed_sub, P.completed_first z h _ (fun u => u.2) (by intros; rfl),
        P.completed_mul, P.completed_step z h, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      have h' (b : α) : P.c b ≤ t - P.c a := by have := hN a; have := hN b; omega
      have hk' : t - P.c a ≤ k := by have := P.pos a; omega
      rw [P.extra_shift z h' hk' a]
      simp only [step]
      ring

end Law
end
end ThresholdHC.Universal.Renewal
