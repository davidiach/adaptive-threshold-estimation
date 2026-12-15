import ThresholdHC.Universal.Renewal
import ThresholdHC.Universal.RenewalLower
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Age of a delayed renewal process

Use finite convolution to avoid any assumptions of stationarity for
the starting draw. The contraction argument uses only the renewal
lower bound and the stationary first moment.
-/

namespace ThresholdHC.Universal.Renewal
noncomputable section
open Finset

private def cv (a b : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), a i * b (n-i)

private theorem cv_comm (a b : ℕ → ℝ) : cv a b = cv b a := by
  funext n
  unfold cv
  rw [← sum_range_reflect (fun i => a i * b (n-i))]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega, mul_comm]

theorem triangular (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (i+1), f j (i-j)) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n-i+1), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => f i (n+1-i)),
      sum_range_succ (fun i => ∑ j ∈ range (n+1-i+1), f i j)]
    simp only [Nat.sub_self, zero_add, sum_range_one, ← add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega]
    conv => rhs; rw [sum_range_succ]

private theorem cv_assoc (a b c : ℕ → ℝ) : cv (cv a b) c = cv a (cv b c) := by
  funext n
  unfold cv
  simp only [sum_mul, mul_sum]
  have h := triangular (fun i j => a i * b j * c (n-i-j)) n
  calc
    _ = _ := by
      convert h using 1
      · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        have := mem_range.mp hi
        have := mem_range.mp hj
        rw [show n-j-(i-j) = n-i by omega]
      · simp only [mul_assoc]

private theorem cv_total (a : ℕ → ℝ) (n : ℕ) :
    cv a (fun _ => 1) n = ∑ i ∈ range (n+1), a i := by simp [cv]

private theorem cv_remove {a b : ℕ → ℝ} (h : ∀ n, cv a b n = 1) (g : ℕ → ℝ) (n : ℕ) :
    cv a (cv g b) n = ∑ i ∈ range (n+1), g i := by
  rw [cv_comm g, ← cv_assoc, show cv a b = fun _ => 1 from funext h, cv_comm, cv_total]

namespace Law
variable {α : Type} [Fintype α] (P : Law α)

/-- Survival probability of a fresh call. -/
def survival (j : ℕ) : ℝ := P.tail j 0

theorem cost_sum {N : ℕ} (hN : ∀ a, P.c a ≤ N) :
    ∑ i ∈ range N, P.survival i = P.cost := by
  unfold survival tail
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [zero_add, Nat.zero_le, true_and, ← mul_sum]
  congr 1
  have ht : ∑ i ∈ range N, (if i < P.c a then (1:ℝ) else 0) =
      ∑ i ∈ range (P.c a), (1:ℝ) := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    have := hN a
    omega
  rw [ht]
  simp

private theorem tail_eq (t s : ℕ) : P.tail t s =
    if s ≤ t then P.survival (t-s) else 0 := by
  split
  next h => simpa [survival] using P.tail_shift h 0
  next h => unfold tail; simp [h]

variable (z : α → ℝ)

/-- Probability that some renewal occurs exactly at time s. -/
def renewal (s : ℕ) : ℝ :=
  ∑ n ∈ range (s+1), P.run z n (fun u => if u.1 = s then 1 else 0)

private theorem renewal_at {s k : ℕ} (hs : s < k) :
    P.renewal z s = ∑ n ∈ range k, P.run z n (fun u => if u.1 = s then 1 else 0) := by
  refine sum_subset (range_mono hs) fun n _ hn => ?_
  have hi : s+1 ≤ n := by simpa using hn
  conv => rhs; rw [← P.run_const z n 0]
  exact P.run_congr z n fun u hu => ite_eq_right (by omega)

private theorem run_sum (n t : ℕ) (g : ℕ → State → ℝ) :
    P.run z n (fun u => ∑ i ∈ range t, g i u) =
      ∑ i ∈ range t, P.run z n (g i) := by
  induction t with
  | zero => simp [P.run_const]
  | succ t ih => simp only [sum_range_succ, P.run_add, ih]

private theorem completed_age {t k : ℕ} (ht : t < k) (f : ℕ → ℝ) :
    P.completed z t k (fun _ u => f (t-u.1)) =
      cv (fun i => f i * P.survival i) (P.renewal z) t := by
  rw [cv_comm]
  let g : ℕ → State → ℝ := fun s u => (f (t-s) * P.survival (t-s)) *
    (if u.1 = s then 1 else 0)
  have cut (u : State) : f (t-u.1) * P.tail t u.1 = ∑ s ∈ range (t+1), g s u := by
    rw [P.tail_eq]
    split
    next h =>
      rw [sum_eq_single_of_mem u.1 (mem_range.mpr (by omega))]
      · simp [g]
      · intro s _ hs; simp [g, Ne.symm hs]
    next h =>
      rw [mul_zero]
      symm
      refine sum_eq_zero fun s hs => ?_
      have := mem_range.mp hs
      simp [g, show u.1 ≠ s by omega]
  simp only [completed, cut, P.run_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [P.renewal_at z (show s < k by have := mem_range.mp hs; omega), mul_comm, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  exact P.run_mul z n _ _

theorem renewal_normalizes (t : ℕ) :
    (∑ i ∈ range (t+1), P.survival i * P.renewal z (t-i)) = 1 := by
  have he := P.completed_age z (Nat.lt_succ_self t) (fun _ => 1)
  simpa only [one_mul, cv, P.normalized z (Nat.lt_succ_self t)] using he.symm

/-- Expected age of the ordinary process at integer time t. -/
def age (t : ℕ) := P.completed z t (t+1) (fun _ u => ((t-u.1:ℕ):ℝ))

theorem age_eq {t k : ℕ} (ht : t < k) :
    P.completed z t k (fun _ u => ((t-u.1:ℕ):ℝ)) = P.age z t := by
  rw [age, P.completed_age z ht (fun i => i), P.completed_age z (Nat.lt_succ_self t) (fun i => i)]

private theorem age_stationary (t : ℕ) :
    cv P.survival (P.age z) t = ∑ i ∈ range (t+1), (i:ℝ) * P.survival i := by
  have h : P.age z = cv (fun i => (i:ℝ) * P.survival i) (P.renewal z) := by
    funext n; exact P.completed_age z (Nat.lt_succ_self n) (fun i => i)
  rw [h]
  exact cv_remove (P.renewal_normalizes z) _ t

theorem age_le {N : ℕ} (hN : ∀ a, P.c a ≤ N) (t : ℕ) : P.age z t ≤ (N:ℝ) := by
  unfold age
  nth_rw 1 [← P.completed_const z (Nat.lt_succ_self t) (N:ℝ)]
  refine sum_le_sum fun n _ => P.run_mono z n fun u _ => ?_
  by_cases ha : P.tail t u.1 = 0
  · simp [ha]
  have := P.tail_support hN ha
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (P.tail_nonneg _ _)


end Law

private def inc (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | n+1 => x (n+1)-x n

private theorem inc_sum (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), inc x i) = x n := by
  induction n with
  | zero => simp [inc]
  | succ n ih => rw [sum_range_succ, ih, inc]; ring

private theorem inc_cv (x u : ℕ → ℝ) :
    cv (inc x) u = inc (cv x u) := by
  funext n
  cases n with
  | zero => simp [cv, inc]
  | succ n =>
    rw [inc, cv, cv, cv, sum_range_succ', sum_range_succ' (fun i => x i * u (n+1-i))]
    simp only [inc, Nat.succ_sub_succ_eq_sub, sub_mul, sum_sub_distrib]
    ring

/-- If the survival-weighted history of x is nonnegative and increasing,
its last value can be bounded using the renewal minorization. -/
private theorem lower_of_increasing {p u : ℕ → ℝ} {c : ℝ} (hu : ∀ n, cv p u n = 1)
    (hl : ∀ i, 0.63 ≤ u i * c) (x : ℕ → ℝ)
    (h : ∀ i, 0 ≤ inc (cv p x) i) (n : ℕ) :
    0.63 * cv p x n ≤ x n * c := by
  have inv : cv (inc (cv p x)) u = x := by
    rw [inc_cv, show cv (cv p x) u = (fun t => ∑ i ∈ range (t+1), x i) from by
      rw [cv_comm (cv p x), cv_comm p x]
      exact funext (cv_remove (show ∀ n, cv u p n = 1 by rw [cv_comm]; exact hu) x)]
    funext j
    cases j with
    | zero => simp [inc]
    | succ k => simp only [inc, sum_range_succ _ (k+1), add_sub_cancel_left]
  calc
    _ = (∑ i ∈ range (n+1), inc (cv p x) i) * 0.63 := by rw [inc_sum, mul_comm]
    _ ≤ cv (inc (cv p x)) u n * c := by
      rw [cv, sum_mul, sum_mul]
      exact sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hl (n-i)) (h i)).trans_eq (mul_assoc _ _ _).symm
    _ = _ := by rw [inv]

private theorem cut_sum {N : ℕ} (f : ℕ → ℝ) (h : ∀ i, N ≤ i → f i = 0)
    {t : ℕ} (ht : N ≤ t) : (∑ i ∈ range t, f i) = ∑ i ∈ range N, f i := by
  symm
  exact sum_subset (range_mono ht) fun i _ hi => h i (by simpa using hi)

private theorem shift_conv {N : ℕ} {p a : ℕ → ℝ}
    (cut : ∀ i, N ≤ i → p i = 0) (c : ℝ) (hc : ∑ i ∈ range N, p i = c)
    (ha : ∀ t, cv p a t = ∑ i ∈ range (t+1), (i:ℝ) * p i)
    (K : ℝ) {T : ℕ} (hT : N ≤ T) (n : ℕ) :
    cv p (fun i => K-a (T+i)) n +
      ∑ j ∈ range T, p (n+1+j) * (K-a (T-1-j)) =
        K * c - ∑ i ∈ range N, (i:ℝ) * p i := by
  let f := fun i => p i * (K-a (T+n-i))
  have hit : ∑ i ∈ range (T+n+1), f i = K*c - ∑ i ∈ range N, (i:ℝ)*p i := by
    have hc' : ∑ i ∈ range (T+n+1), p i = c := (cut_sum p cut (by omega)).trans hc
    have ha' := ha (T+n)
    rw [cut_sum _ (N := N) (fun i hi => by rw [cut i hi, mul_zero]) (by omega)] at ha'
    simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, hc']
    rw [mul_comm c, ← ha']; rfl
  rw [← hit, show T+n+1 = n+1+T by omega, sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [f, show T+n-i = T+(n-i) by omega]
  · refine sum_congr rfl fun j hj => ?_
    simp only [f, show T+n-(n+1+j) = T-1-j by omega]

/-- At time N-1 the renewal lower bound already supplies a fraction
0.63 of the stationary age law. Each extra 2N steps contracts the
remaining discrepancy by at least the same fraction. -/
private theorem ordinary_aux {N : ℕ} {p a u : ℕ → ℝ}
    (nonneg : ∀ i, 0 ≤ p i) (cut : ∀ i, N ≤ i → p i = 0)
    (anti : ∀ i, p (i+1) ≤ p i) (c : ℝ) (hc : ∑ i ∈ range N, p i = c)
    (hcpos : 0 < c)
    (ha : ∀ t, cv p a t = ∑ i ∈ range (t+1), (i:ℝ) * p i)
    (hu : ∀ n, cv p u n = 1) (hl : ∀ i, 0.63 ≤ u i * c)
    (B : ℝ) (hb : ∑ i ∈ range N, (i:ℝ)*p i ≤ B*c)
    (r : ℕ) (t : ℕ) (ht : (2*r+1)*N ≤ t+1) :
    a t ≤ B + 0.37^(r+1)*((N:ℝ)-B) := by
  have finish (K : ℝ) (t : ℕ)
      (h : 0.63 * (K*c - ∑ i ∈ range N, (i:ℝ)*p i) ≤ (K-a t)*c) :
      a t ≤ B + 0.37*(K-B) := by
    apply le_of_mul_le_mul_right _ hcpos
    linarith only [h, hb]
  induction r generalizing t with
  | zero =>
    have hN : N ≤ t+1 := by simpa using ht
    let x := fun i => (N:ℝ) - a i
    have hx (n : ℕ) : cv p x n = ∑ i ∈ range (n+1), ((N:ℝ)-i) * p i := by
      have ha' := ha n
      simp only [cv] at ha'
      simp only [cv, x, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, ← mul_sum, ha']
      ring
    have hi (n : ℕ) : 0 ≤ inc (cv p x) n := by
      have pos (i : ℕ) : 0 ≤ ((N:ℝ)-i) * p i := by
        by_cases h : N ≤ i
        · rw [cut i h, mul_zero]
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show i ≤ N by omega))) (nonneg i)
      cases n with
      | zero => rw [inc, hx, sum_range_one]; exact pos _
      | succ n =>
        rw [inc, hx, hx, sum_range_succ, add_sub_cancel_left]
        exact pos _
    have h := lower_of_increasing hu hl x hi t
    rw [hx, cut_sum _ (N := N) (fun i hi => by rw [cut i hi, mul_zero]) hN] at h
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hc] at h
    simpa using finish N t h
  | succ r ih =>
    let m := (2*r+1)*N
    let T := m+N
    let K := B + 0.37^(r+1)*((N:ℝ)-B)
    let x := fun i => K - a (T+i)
    have hT : N ≤ T := by dsimp [T]; omega
    have hx := shift_conv cut c hc ha K hT
    have hi (n : ℕ) : 0 ≤ inc (cv p x) n := by
      cases n with
      | zero =>
        rw [inc, cv, sum_range_one]
        exact mul_nonneg (nonneg _) (sub_nonneg.mpr (ih _ (by dsimp [T,m]; omega)))
      | succ n =>
        rw [inc]
        apply sub_nonneg.mpr
        have hh : ∑ j ∈ range T, p (n+1+1+j) * (K-a (T-1-j)) ≤
            ∑ j ∈ range T, p (n+1+j) * (K-a (T-1-j)) := by
          refine sum_le_sum fun j _ => ?_
          by_cases hj : N ≤ j
          · rw [cut _ (by omega), cut (n+1+j) (by omega), zero_mul]
          have he : a (T-1-j) ≤ K := ih _ (by dsimp [T,m]; omega)
          rw [show n+1+1+j = n+1+j+1 by omega]
          exact mul_le_mul_of_nonneg_right (anti _) (sub_nonneg.mpr he)
        dsimp only [x]
        linarith only [hx n, hx (n+1), hh]
    have hn : N ≤ t-T+1 := by
      have he : (2*(r+1)+1)*N = T+N := by dsimp [T,m]; ring
      rw [he] at ht
      omega
    have h := lower_of_increasing hu hl x hi (t-T)
    have hEnd := hx (t-T)
    rw [sum_eq_zero (fun j _ => by rw [cut (t-T+1+j) (by omega), zero_mul]), add_zero] at hEnd
    have htT : T ≤ t := by
      by_cases hn' : 0 < N
      · have he : (2*(r+1)+1)*N = T+N := by dsimp [T,m]; ring
        rw [he] at ht
        omega
      · dsimp [T,m]; simp [show N = 0 by omega]
    dsimp only [x] at h
    rw [hEnd, Nat.add_sub_of_le htT] at h
    have he := finish K t h
    dsimp only [K] at he
    rw [pow_succ _ (r+1)]
    linarith only [he]


namespace Law

variable {α : Type} [Fintype α] (P : Law α) (z : α → ℝ)
  {N t k : ℕ}

theorem age_ordinary (hN : ∀ a, P.c a ≤ N) (hr : Regular N P.survival)
    (ht : 11*N ≤ t+1) :
    P.age z t ≤ ((N:ℝ)-1)/3 + 0.003*N := by
  have hh (i : ℕ) : 0.63 ≤ P.renewal z i * P.cost := by
    rw [← P.cost_sum hN]
    exact hr.renewal_lower (P.renewal_normalizes z) i
  have hstat := hr.stationary
  rw [P.cost_sum hN] at hstat
  have hu : ∀ n, cv P.survival (P.renewal z) n = 1 := P.renewal_normalizes z
  have hx := ordinary_aux (fun i => P.tail_nonneg i 0) hr.cut hr.decreasing
    P.cost (P.cost_sum hN) P.cost_pos (P.age_stationary z) hu hh _ hstat 5 t ht
  have hp : (1:ℝ) ≤ N := P.one_le_cost.trans (P.cost_le hN)
  linarith only [hx, hp]

/-- Expected age bound (2) for the delayed process. The initial interval
has its size-biased law, not the age-stationary law. -/
theorem age_delayed (hN : ∀ a, P.c a ≤ N) (hr : Regular N P.survival)
    (ht : 12*N ≤ t+1) (hk : t ≤ k) :
    P.delayed z t k (fun _ u => ((t-u.1:ℕ):ℝ)) ≤ ((N:ℝ)-1)/3 + 0.003*N := by
  have hp : 1 ≤ N := by exact_mod_cast P.one_le_cost.trans (P.cost_le hN)
  have kt : 0 < k := by omega
  conv => rhs; rw [← P.delayed_const z hk kt (((N:ℝ)-1)/3 + 0.003*N)]
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (mul_nonneg (P.nonneg a) (Nat.cast_nonneg _)) P.cost_pos.le)
  have ha := hN a
  have hs : t-P.c a < k := by have := P.pos a; omega
  simp only [step, Prod.fst_add, ← Nat.sub_sub]
  rw [P.age_eq z hs, P.completed_const z hs]
  exact P.age_ordinary z hN hr (by omega)

end Law
end
end ThresholdHC.Universal.Renewal
