import ThresholdHC.Universal.BalanceCall

/-!
# Increments in the cap

Increasing the cap from n to n+1 changes only the surviving paths.
The formulas use the conditional one-step update, with the natural
stop mass on the last flip retained in the ordinary score.
-/
noncomputable section
namespace ThresholdHC.Universal.Moments
open Finset Likelihood CapFlow

def raw (r : ℝ) (N : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ j ∈ range N, ∑ k ∈ range (j+2), stopped r j k * f (j+1) k) +
  ∑ k ∈ range (N+1), alive r N k * f N k

def jump (r : ℝ) (f : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ((1+r) * f (n+1) (k+1) + (1-r) * f (n+1) k)/2 - f n k

theorem raw_zero (r : ℝ) (f : ℕ → ℕ → ℝ) : raw r 0 f = f 0 0 := by
  simp [raw, alive, mass, word]

private theorem split_incoming (r : ℝ) (n k : ℕ) (hk : k ≤ n+1) :
    stopped r n k + alive r (n+1) k = incoming n k * word r (n+1) k := by
  unfold stopped alive
  rw [← mass_step n k hk]
  ring

theorem raw_succ (r : ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    raw r (n+1) f = raw r n f + ∑ k ∈ range (n+1), alive r n k * jump r f n k := by
  have hh :
      ∑ k ∈ range (n+2), (stopped r n k + alive r (n+1) k) * f (n+1) k =
      ∑ k ∈ range (n+1), alive r n k * (f n k + jump r f n k) := by
    calc
      _ = ∑ k ∈ range (n+2), incoming n k * (word r (n+1) k * f (n+1) k) := by
        refine sum_congr rfl fun k hk => ?_
        rw [split_incoming _ _ _ (Nat.le_of_lt_succ (mem_range.mp hk)), mul_assoc]
      _ = _ := by
        rw [incoming_expectation]
        refine sum_congr rfl fun k hk => ?_
        have h := mem_range.mp hk
        unfold alive word jump
        rw [show n+1-(k+1)=n-k by omega, show n+1-k=n-k+1 by omega, pow_succ, pow_succ]
        ring
  simp only [add_mul, mul_add, sum_add_distrib] at hh
  unfold raw
  rw [sum_range_succ _ n, add_assoc, hh, add_assoc]

theorem natural_cost (N : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    ∑ o, p N r o * f (c N o) = raw r N (fun n _ => f n) :=
  sum_outcome N r (fun j _ => f (j+1)) (fun _ => f N) _ (fun _ _ => rfl) (fun _ => rfl)

theorem p_total (N : ℕ) (r : ℝ) : ∑ o, p N r o = 1 := by
  have he := natural_cost N r (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  clear he
  induction N with
  | zero => rw [raw_zero]
  | succ n ih =>
    rw [raw_succ, ih, add_eq_left]
    exact sum_eq_zero fun _ _ => by unfold jump; ring

theorem mean_c (N : ℕ) (r : ℝ) : ∑ o, p N r o * (c N o:ℝ) = cost r N := by
  rw [natural_cost N r Nat.cast]
  induction N with
  | zero => simp [raw_zero,cost]
  | succ n ih =>
    rw [raw_succ, ih, cost, cost, sum_range_succ (g r)]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    unfold alive jump
    push_cast
    ring

theorem p_tail (N : ℕ) (r : ℝ) (i : ℕ) :
    ∑ o, p N r o * (if i < c N o then 1 else 0) = if i < N then g r i else 0 := by
  rw [natural_cost N r (fun j => if i < j then 1 else 0)]
  induction N with
  | zero => simp [raw_zero]
  | succ n ih =>
    rw [raw_succ,ih]
    rcases lt_trichotomy i n with h|rfl|h
    · simp only [jump,h,show i<n+1 by omega, ↓reduceIte, add_eq_left]
      exact sum_eq_zero fun _ _ => by ring
    · simp only [jump,lt_self_iff_false, Nat.lt_succ_self, ↓reduceIte, zero_add]
      refine sum_congr rfl fun _ _ => ?_
      unfold alive
      ring
    · simp [jump, h.not_gt, show ¬ i<n+1 by omega]

theorem live_first (r : ℝ) (N : ℕ) :
    ∑ k ∈ range (N+1), alive r N k * bal N k = (N:ℝ) * (r/2) * g r (N-1) := by
  cases N with
  | zero => simp [bal]
  | succ n => simpa only [Nat.succ_sub_one, Nat.cast_succ, bal, alive] using g_center r n

theorem live_second (r : ℝ) (N : ℕ) :
    ∑ k ∈ range (N+1), alive r N k * bal N k ^ 2 = (N:ℝ)^2 * (g r (N-1) - g r N) := by
  cases N with
  | zero => simp [bal]
  | succ n =>
    have h := g_up r n (fun _ => 1)
    have h' := g_down r n (fun _ => 1)
    simp only [mul_one] at h h'
    have haux :
        ∑ k ∈ range (n+2), alive r (n+1) k * bal (n+1) k ^ 2 =
        2 * (∑ k ∈ range (n+2), alive r (n+1) k * (k:ℝ)^2) +
        2 * (∑ k ∈ range (n+2), alive r (n+1) k * ((n:ℝ)+1-k)^2) -
        ((n:ℝ)+1)^2 * g r (n+1) := by
      unfold g alive bal
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun _ _ => ?_
      push_cast
      ring
    unfold alive at *
    rw [haux,h,h', Nat.succ_sub_one]
    unfold g
    push_cast
    ring

theorem raw_first (r : ℝ) (N : ℕ) : raw r N bal = r * cost r N := by
  induction N with
  | zero => simp [raw_zero,bal,cost]
  | succ n ih =>
    rw [raw_succ, ih, cost, cost, sum_range_succ (g r), mul_add, add_right_inj]
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    unfold jump alive bal
    push_cast
    ring

private theorem sq_jump (r : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), alive r n k * jump r (fun j i => bal j i ^ 2) n k =
      (4*n+3:ℝ)*g r n - 4*(n+1:ℝ)*g r (n+1) := by
  have h := g_next r n
  calc
    _ = g r n + 2*r*(∑ k ∈ range (n+1), (mass n k*word r n k)*(2*(k:ℝ)-n)) := by
      unfold g
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      unfold jump alive bal
      push_cast
      ring
    _ = _ := by linarith only [h]

theorem raw_second (r : ℝ) (N : ℕ) :
    raw r N (fun j i => bal j i ^ 2) = 3*cost r N - 4*N*g r N := by
  induction N with
  | zero => simp [raw_zero,bal,cost]
  | succ n ih =>
    rw [raw_succ, ih, sq_jump, cost, cost, sum_range_succ (g r)]
    push_cast
    ring

theorem raw_second_cost (r : ℝ) (N : ℕ) :
    raw r N (fun j i => bal j i ^ 2 * j) =
    4*cost r N + 9*age r N - (N:ℝ)^2*(4*g r N + g r (N-1)) := by
  induction N with
  | zero => simp [raw_zero,bal,cost,age]
  | succ n ih =>
    have h :
        ∑ k ∈ range (n+1), alive r n k * jump r (fun j i => bal j i ^ 2 * j) n k =
        ((n:ℝ)+1) * ((4*n+3:ℝ)*g r n - 4*(n+1:ℝ)*g r (n+1)) +
        (n:ℝ)^2 * (g r (n-1) - g r n) := by
      rw [← sq_jump, ← live_second, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun _ _ => ?_
      unfold jump
      push_cast
      ring
    rw [raw_succ, ih, h, cost, cost, age, age, sum_range_succ, sum_range_succ, Nat.succ_sub_one]
    push_cast
    ring

end ThresholdHC.Universal.Moments
