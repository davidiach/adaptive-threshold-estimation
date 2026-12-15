import ThresholdHC.Tilt.Flow
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact surviving and natural-stop masses for the tilted rule

The recursion starts from the empty prefix and uses the stopping
probability on every draw through the cap. No division by a coin bias
is needed, so the endpoint laws are included.
-/

noncomputable section
namespace ThresholdHC.Tilt

def mass (p : ℝ) (n k : ℕ) : ℝ :=
  (n.choose k : ℝ)^2 * p^k * (1-p)^(n-k) / 2^n

def balance (n k : ℕ) : ℝ := 2*(k : ℝ) - n

/-- Incoming mass at k heads after appending one flip to a row. -/
def append (p : ℝ) (n k : ℕ) (row : ℕ → ℝ) : ℝ :=
  (if k = 0 then 0 else p * row (k-1)) + (if k ≤ n then (1-p) * row k else 0)

def alive (N p : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k =>
    append p n k (alive N p n) * (1 - stop N (n+1) (balance (n+1) k))

def stopped (N p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, k => append p n k (alive N p n) * stop N (n+1) (balance (n+1) k)

theorem add_head (p : ℝ) (n k : ℕ) :
    (if k = 0 then 0 else p * mass p n (k-1)) =
      mass p (n+1) k * (2*((k:ℝ)/(n+1))^2) := by
  cases k with
  | zero => simp
  | succ k =>
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
    push_cast at e
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, mass, Nat.add_sub_add_right]
    push_cast
    rw [pow_succ p, pow_succ (2:ℝ)]
    field_simp
    linarith only [congrArg (fun x : ℝ => x^2 * p^k * p * (1-p)^(n-k)) e]

theorem add_tail (p : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    (if k ≤ n then (1-p) * mass p n k else 0) =
      mass p (n+1) k * (2*(1-(k:ℝ)/(n+1))^2) := by
  by_cases h : k ≤ n
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at e
    rw [ite_eq_left h, mass, mass, show n+1-k=n-k+1 by omega, pow_succ (1-p),
      pow_succ (2:ℝ)]
    field_simp
    linarith only [congrArg (fun x : ℝ => x^2 * p^k * (1-p) * (1-p)^(n-k)) e]
  · have e : k = n+1 := by omega
    rw [ite_eq_right h, e, Nat.cast_add, Nat.cast_one, div_self (by positivity)]
    ring

private theorem append_mass (p N : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    append p n k (fun i => mass p n i * H N n (balance n i)) =
      mass p (n+1) k * incoming N (n+1) (balance (n+1) k) := by
  have eh :
      (if k = 0 then 0 else p * (mass p n (k-1) * H N n (balance n (k-1)))) =
      (if k = 0 then 0 else p * mass p n (k-1)) * H N n (balance (n+1) k - 1) := by
    split
    · simp
    next h =>
      have he : balance n (k-1) = balance (n+1) k - 1 := by
        unfold balance
        push_cast [Nat.cast_sub (show 1 ≤ k by omega)]
        ring
      rw [he, mul_assoc]
  have et :
      (if k ≤ n then (1-p) * (mass p n k * H N n (balance n k)) else 0) =
      (if k ≤ n then (1-p) * mass p n k else 0) * H N n (balance (n+1) k + 1) := by
    have he : balance n k = balance (n+1) k + 1 := by unfold balance; push_cast; ring
    split
    · rw [he, mul_assoc]
    · simp
  have he : ((n:ℝ) + 1 + balance (n+1) k)/2 = (k:ℝ) := by unfold balance; push_cast; ring
  unfold append incoming
  dsimp only
  rw [eh, et, add_head, add_tail p n k hk, he, add_sub_cancel_right]
  ring

private theorem append_alive (N p : ℝ) (n k : ℕ) (hk : k ≤ n+1)
    (ih : ∀ i ≤ n, alive N p n i = mass p n i * H N n (balance n i)) :
    append p n k (alive N p n) =
      mass p (n+1) k * incoming N (n+1) (balance (n+1) k) := by
  rw [← append_mass p N n k hk]
  unfold append
  rw [ih (k-1) (by omega)]
  by_cases h : k ≤ n
  · rw [ih k h]
  · simp [h]

/-- At every reachable head count, the survivor mass has the prescribed
tilt of the original binomial-square formula. -/
theorem alive_eq (N p : ℝ) (n k : ℕ) (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    alive N p n k = mass p n k * H N n (balance n k) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this, alive, mass, balance, H_zero]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rw [alive, append_alive N p n k hk (fun i hi => ih i (by linarith) hi), Nat.cast_succ]
    exact (flow_split (by simp) hn (balance (n+1) k) (mass p (n+1) k)).1

/-- Natural stops include the last stopping draw, before any forced exit. -/
theorem stopped_eq (N p : ℝ) (n k : ℕ) (hpos : 0 < n) (hn : (n:ℝ) ≤ N) (hk : k ≤ n) :
    stopped N p n k = mass p n k * (balance n k ^ 2 / (n:ℝ)^2) * B N n (balance n k) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at hn
    have ih i hi := alive_eq N p n i (by linarith) hi
    rw [stopped, append_alive N p n k hk ih, Nat.cast_succ]
    exact (flow_split (by simp) hn (balance (n+1) k) (mass p (n+1) k)).2

end ThresholdHC.Tilt
end
