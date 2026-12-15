import ThresholdHC.Universal.Likelihood
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From balance stopping to a finite history calculation

A cohort contains all the surviving prefixes of a call that share the history
at its start. The choice of cap is made at the start. We retain the history's
weight before testing for survival. This avoids conditioning on a null event.
-/

noncomputable section
namespace ThresholdHC.Universal.CapFlow
open Likelihood Finset

/-- Probability of retaining a prefix with k heads through the natural stop draw. -/
def keep (n k : ℕ) : ℝ :=
  (n:ℝ)^2 / ((n:ℝ)^2 + (2*(k:ℝ)-n)^2)

/-- Fair mass just after the next flip and before the natural stop draw. -/
def incoming (n k : ℕ) : ℝ :=
  (mass n k + if k = 0 then 0 else mass n (k-1))/2

/-- The survivor identity includes the two extreme paths with all bits identical. -/
theorem mass_step (n k : ℕ) (hk : k ≤ n+1) :
    incoming n k * keep (n+1) k = mass (n+1) k := by
  have ht : (n.choose k:ℝ) * (n+1) = ((n+1).choose k:ℝ) * ((n:ℝ)+1-k) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at e
    exact e
  have hh : (if k = 0 then 0 else mass n (k-1)) * ((n:ℝ)+1)^2 =
      ((n+1).choose k:ℝ)^2 * (k:ℝ)^2 / 4^n := by
    cases k with
    | zero => simp
    | succ k =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
      push_cast at e
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, mass]
      rw [div_mul_eq_mul_div, mul_comm ((n.choose k:ℝ)^2), ← mul_pow, e, mul_pow]
      push_cast
      rfl
  have hpos : 0 < ((n:ℝ)+1)^2 + (2*(k:ℝ)-((n:ℝ)+1))^2 := by positivity
  unfold incoming keep
  push_cast
  rw [← mul_div_assoc, div_eq_iff hpos.ne', div_mul_eq_mul_div, add_mul, hh]
  unfold mass
  rw [div_mul_eq_mul_div, ← mul_pow, ht, pow_succ (4:ℝ)]
  ring

theorem incoming_expectation (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+2), incoming n k * f k =
      ∑ k ∈ range (n+1), mass n k * ((f (k+1) + f k)/2) := by
  unfold incoming
  simp_rw [div_mul_eq_mul_div, add_mul, ← mul_div_assoc, mul_add, add_div]
  rw [sum_add_distrib, sum_add_distrib, sum_range_succ _ (n+1), sum_range_succ' _ (n+1)]
  simp [mass, add_comm]

private theorem word_tail (r : ℝ) (n k : ℕ) (hk : k ≤ n) :
    word r (n+1) k = word r n k * (1-r) := by
  unfold word
  rw [show n+1-k=n-k+1 by omega, pow_succ, mul_assoc]

private theorem word_head (r : ℝ) (n k : ℕ) :
    word r (n+1) (k+1) = word r n k * (1+r) := by
  unfold word
  rw [Nat.add_sub_add_right, pow_succ]
  ring

theorem later_eq (n : ℕ) (r P Q : ℝ) (f : Test) :
    later r P Q n f =
    ∑ k ∈ range (n+2), incoming n k *
        f (P * mix (word r (n+1) k)) (Q * mix (word (-r) (n+1) k)) := by
  rw [incoming_expectation]
  apply sum_congr rfl
  intro k hk
  have h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [word_head, word_head, word_tail _ _ _ h, word_tail _ _ _ h, sub_neg_eq_add, ← sub_eq_add_neg]


/-- The extra flips left after the next one, the age and the two likelihood
ratios accumulated before the current call. -/
structure Call where
  extra : ℕ
  age : ℕ
  pos : ℝ
  neg : ℝ

/-- A finite collection of cohorts. Different indices may carry identical
states and can have different future cap choices. Omit zero-weight indices. -/
structure Frame where
  ι : Type
  s : Finset ι
  w : ι → ℝ
  x : ι → Call
  hw : ∀ i ∈ s, 0 < w i

/-- A new cap can be chosen by an arbitrary lottery after a completed call.
The value drawn is the cap minus one. -/
structure Lottery where
  s : Finset ℕ
  w : ℕ → ℝ
  hw : ∀ j ∈ s, 0 ≤ w j
  total : ∑ j ∈ s, w j = 1

def Lottery.mean (l : Lottery) (g : ℕ → ℝ) := ∑ j ∈ l.s, l.w j * g j

theorem Lottery.const (l : Lottery) (a : ℝ) : l.mean (fun _ => a) = a := by
  rw [Lottery.mean, ← sum_mul, l.total, one_mul]

def Frame.eval (b : Frame) (g : Call → ℝ) : ℝ :=
  ∑ i ∈ b.s, b.w i * g (b.x i)

def Call.read (r : ℝ) (x : Call) (f : Test) : ℝ := now r x.pos x.neg x.age f
def Frame.read (r : ℝ) (b : Frame) (f : Test) : ℝ := b.eval (fun x => x.read r f)

def Call.advance (x : Call) : Call := ⟨x.extra-1,x.age+1,x.pos,x.neg⟩

def Call.restart (r : ℝ) (x : Call) (k l : ℕ) : Call :=
  ⟨l,0,x.pos * mix (word r (x.age+1) k), x.neg * mix (word (-r) (x.age+1) k)⟩

/-- Unnormalized update of one cohort. On survival, the next cohort still
has the original weight. Its survival mass is included by 'read'.
On a natural or forced stop, multiply by that stop's probability. -/
def update (r : ℝ) (x : Call) (l : ℕ → Lottery) (g : Call → ℝ) : ℝ :=
  (if x.extra = 0 then 0 else g x.advance) +
  ∑ k ∈ range (x.age+2), incoming x.age k *
    (1 - if x.extra = 0 then 0 else keep (x.age+1) k) *
    (l k).mean (fun j => g (x.restart r k j))

def Evolves (r : ℝ) (b c : Frame) : Prop :=
  ∃ l : b.ι → ℕ → Lottery, ∀ g, c.eval g =
    ∑ i ∈ b.s, b.w i * update r (b.x i) (l i) g

/-- The process starts on fresh coins. All future cap lotteries may depend
on the completed history and head count, including at the last flip. -/
structure Process (r : ℝ) (m : ℕ) where
  stage : ℕ → Frame
  start : ∀ i ∈ (stage 0).s, ∃ l, (stage 0).x i = ⟨l,0,1,1⟩
  total : ∑ i ∈ (stage 0).s, (stage 0).w i = 1
  step : ∀ t < m, Evolves r (stage t) (stage (t+1))

theorem fresh (r P Q : ℝ) (l : ℕ) (f : Test) :
    Call.read r ⟨l,0,P,Q⟩ f = f P Q := by
  norm_num [Call.read, now, mass, word, mix]

theorem update_read (r : ℝ) (x : Call) (l : ℕ → Lottery) (f : Test) :
    update r x l (fun y => y.read r f) = later r x.pos x.neg x.age f := by
  rw [later_eq, update]
  simp only [Call.restart, fresh, Lottery.const]
  by_cases hx : x.extra = 0
  · simp [hx]
  simp only [hx, ↓reduceIte, Call.read, Call.advance, now]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [← mass_step x.age k (Nat.le_of_lt_succ (mem_range.mp hk))]
  ring

theorem initial {r : ℝ} {m : ℕ} (p : Process r m) (f : Test) :
    Frame.read r (p.stage 0) f = f 1 1 := by
  unfold Frame.read Frame.eval
  calc
    _ = ∑ i ∈ (p.stage 0).s, (p.stage 0).w i * f 1 1 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨l, e⟩ := p.start i hi
      simp only [e, fresh]
    _ = _ := by rw [← sum_mul, p.total, one_mul]


/-- The factor 1/10 in the exponent is the mass of the nonzero drift. -/
theorem mix_pow {x : ℝ} (hx : 0 ≤ x) : x ≤ mix x ^ 10 := by
  have e := one_add_mul_le_pow (show (-2:ℝ) ≤ (x-1)/10 by linarith) 10
  rw [show mix x = 1 + (x-1)/10 by unfold mix; ring]
  norm_num at e
  linarith

def Good (r : ℝ) (t : ℕ) (x : Call) : Prop :=
  0 ≤ x.pos ∧ 0 ≤ x.neg ∧
  (1-r^2)^t ≤ (x.pos*x.neg)^10 * (1-r^2)^x.age

theorem Good.advance {r : ℝ} {t : ℕ} {x : Call} (h : Good r t x)
    (hr : r^2 < 1) : Good r (t+1) x.advance := by
  refine ⟨h.1,h.2.1,?_⟩
  simp only [Call.advance, pow_succ _ t, pow_succ _ x.age, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.2.2 (by linarith)

theorem Good.finish {r : ℝ} {t : ℕ} {x : Call} (h : Good r t x)
    (hr : r^2 < 1) {k : ℕ} (hk : k ≤ x.age) :
    let a := x.pos * mix (word r x.age k)
    let b := x.neg * mix (word (-r) x.age k)
    0 ≤ a ∧ 0 ≤ b ∧ (1-r^2)^t ≤ (a*b)^10 := by
  have hp := word_nonneg hr x.age k
  have hq := word_nonneg (show (-r)^2 < 1 by simpa using hr) x.age k
  refine ⟨mul_nonneg h.1 (by unfold mix; positivity),
          mul_nonneg h.2.1 (by unfold mix; positivity), ?_⟩
  refine le_trans h.2.2 ?_

  rw [mul_mul_mul_comm x.pos, mul_pow (x.pos*x.neg), mul_pow (mix _) (mix _), ← word_product r hk]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (mix_pow hp) (mix_pow hq) hq
    (hp.trans (mix_pow hp))) (by positivity)

theorem Good.restart {r : ℝ} {t : ℕ} {x : Call} (h : Good r t x)
    (hr : r^2 < 1) {k : ℕ} (hk : k ≤ x.age+1) (l : ℕ) :
    Good r (t+1) (x.restart r k l) := by
  simpa only [Good, Call.advance, Call.restart, pow_zero, mul_one] using
    (h.advance hr).finish hr (k:=k) hk

/-- All frame weights are positive. A sum of tests vanishes on a frame
if the test vanishes on every state the frame can reach. -/
theorem supported {r : ℝ} {m : ℕ} (p : Process r m) (hr : r^2 < 1)
    (t : ℕ) (ht : t ≤ m) : ∀ i ∈ (p.stage t).s, Good r t ((p.stage t).x i) := by
  classical
  induction t with
  | zero =>
    intro i hi
    obtain ⟨l,e⟩ := p.start i hi
    simp [e, Good]
  | succ t ih =>
    obtain ⟨l,hl⟩ := p.step t ht
    let bad : Call → ℝ := fun x => if Good r (t+1) x then 0 else 1
    have hz : (p.stage (t+1)).eval bad = 0 := by
      rw [hl]
      refine sum_eq_zero fun i hi => ?_
      have hx := ih (by omega) i hi
      have hh : bad ((p.stage t).x i).advance = 0 := ite_eq_left (hx.advance hr)
      rw [update, hh, ite_self, zero_add]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro k hk
      have hb (j : ℕ) : bad (((p.stage t).x i).restart r k j) = 0 :=
        ite_eq_left (hx.restart hr (Nat.le_of_lt_succ (mem_range.mp hk)) j)
      simp only [hb, Lottery.const, mul_zero]
    intro i hi
    have hn (j) (hj : j ∈ (p.stage (t+1)).s) :
        0 ≤ (p.stage (t+1)).w j * bad ((p.stage (t+1)).x j) := by
      apply mul_nonneg ((p.stage (t+1)).hw j hj).le
      unfold bad
      split <;> norm_num
    have hv := (sum_eq_zero_iff_of_nonneg hn).mp hz i hi
    by_contra hb
    simp only [bad, ite_eq_right hb, mul_one] at hv
    exact ((p.stage (t+1)).hw i hi).ne' hv

theorem balanceStep {r : ℝ} {m : ℕ} (p : Process r m) (hr : r^2 < 1)
    (t : ℕ) (ht : t < m) :
    BalanceStep r (Frame.read r (p.stage t)) (Frame.read r (p.stage (t+1))) := by
  obtain ⟨l,hl⟩ := p.step t ht
  let b := p.stage t
  refine ⟨b.ι, b.s, b.w, (fun i => (b.x i).pos), (fun i => (b.x i).neg),
    (fun i => (b.x i).age), ?_, fun _ => rfl, ?_⟩
  · intro i hi
    have h := supported p hr t ht.le i hi
    exact ⟨(b.hw i hi).le,h.1,h.2.1⟩
  intro f
  rw [Frame.read, hl]
  simp only [update_read, b]


/-- The terminal table may refine the likelihood pairs arbitrarily. This
allows a different report on each full transcript or seed outcome. -/
theorem terminal_support {r : ℝ} {m : ℕ} (p : Process r m) (hr : r^2 < 1)
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hterm : ∀ f, Frame.read r (p.stage m) f = ∑ i ∈ s, w i * f (P i) (Q i)) :
    ∀ i ∈ s, 0 ≤ P i ∧ 0 ≤ Q i ∧ (1-r^2)^m ≤ (P i * Q i)^10 := by
  classical
  let bad : Test := fun a b => if 0 ≤ a ∧ 0 ≤ b ∧ (1-r^2)^m ≤ (a*b)^10 then 0 else 1
  have hz : ∑ i ∈ s, w i * bad (P i) (Q i) = 0 := by
    rw [← hterm]
    refine sum_eq_zero fun i hi => mul_eq_zero_of_right _ ?_
    unfold Call.read now
    refine sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_
    exact ite_eq_left ((supported p hr m le_rfl i hi).finish hr
      (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hn (i) (hi : i ∈ s) : 0 ≤ w i * bad (P i) (Q i) := by
    apply mul_nonneg (hw i hi).le
    unfold bad
    split <;> norm_num
  intro i hi
  by_contra hb
  have hv := (sum_eq_zero_iff_of_nonneg hn).mp hz i hi
  simp only [bad, ite_eq_right hb, mul_one] at hv
  exact (hw i hi).ne' hv

theorem weighted_risk {r : ℝ} {m : ℕ} (p : Process r m) (hm : 256 ≤ m)
    (hrm : (m:ℝ)*r^2 = 16) {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i)
    (hterm : ∀ f, Frame.read r (p.stage m) f = ∑ i ∈ s, w i * f (P i) (Q i))
    (Y : ι → ℝ) :
    (3+(19/20)^2)*(if 4096 ≤ m then (0.5033:ℝ) else 0.5031)^2 <
      ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  have hmr : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hr : r^2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (m:ℝ))
    linarith
  have hs := terminal_support p hr s w P Q hw hterm
  have hp i hi := (hs i hi).1
  have hq i hi := (hs i hi).2.1
  have hu (i) (hi : i ∈ s) : (1-16/(m:ℝ))^m ≤ (P i*Q i)^10 := by
    rw [show 16/(m:ℝ) = r^2 from
      (div_eq_iff (by linarith : (m:ℝ) ≠ 0)).mpr (by linarith)]
    exact (hs i hi).2.2
  split
  next h =>
    exact risk4096 h r hrm (fun t => Frame.read r (p.stage t))
      (initial p) (balanceStep p hr) s w P Q (fun i hi => (hw i hi).le) hp hq hterm hu Y
  next =>
    exact risk256 hm r hrm (fun t => Frame.read r (p.stage t))
      (initial p) (balanceStep p hr) s w P Q (fun i hi => (hw i hi).le) hp hq hterm hu Y

end ThresholdHC.Universal.CapFlow
end
