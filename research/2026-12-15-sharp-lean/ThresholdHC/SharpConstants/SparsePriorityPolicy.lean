import ThresholdHC.SharpConstants.SparseSignal

/-!
# Continuation after a first hit, on actual fair tapes

With too few steps left to grow a fresh long run, bound each recorded label
by the value from reading it on every remaining flip. Immediately after the
first hit all the other such bounds are zero by the cap.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

def runWeight (w : List Bool) : ℝ := (word (1/2) w + word (-1/2) w)/2

theorem weight_update (b : Bool) (w : List Bool) :
    runWeight (b::b::w) = 2 * runWeight (b::w) ∧ runWeight ((!b)::b::w) = 0 := by
  cases b <;> norm_num [runWeight,word]

theorem weight_one (b : Bool) : runWeight [b] = 1 := by cases b <;> norm_num [runWeight,word]

theorem weight_cases (b : Bool) (w : List Bool) :
    runWeight (b::w) = 0 ∨ runWeight (b::w) = 2^w.length := by
  induction w generalizing b with
  | nil => right; simpa using weight_one b
  | cons c w ih =>
    by_cases h : b = c
    · subst b
      rw [(weight_update c w).1,List.length_cons,pow_succ']
      rcases ih c with h|h <;> simp [h]
    · left
      rw [show b = !c by cases b <;> cases c <;> simp_all]
      exact (weight_update c w).2

def remainingPrize (e : ℝ) (r : ℕ) (W : ℝ) := (1/2:ℝ)^r * runPrize e (2^r*W)

@[simp] theorem remainingPrize_zero (e : ℝ) (r : ℕ) : remainingPrize e r 0 = 0 := by
  simp [remainingPrize,runPrize]

theorem remainingPrize_step (e : ℝ) (r : ℕ) (W : ℝ) :
    remainingPrize e (r+1) W = remainingPrize e r (2*W)/2 := by
  rw [remainingPrize,remainingPrize,pow_succ,pow_succ,mul_assoc (2^r) 2]
  ring

private def allowance (e : ℝ) (k r : ℕ) (w : List Bool) :=
  if k+2 ≤ w.length+r then remainingPrize e r (runWeight w) else 0

private def credits (e : ℝ) (k r : ℕ) (T : Tape) := (T.map (allowance e k r)).sum

variable {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
include he he'

theorem remainingPrize_nonneg {W : ℝ} (hw : 0 ≤ W) (r : ℕ) : 0 ≤ remainingPrize e r W := by
  have := sub_pos.mpr he'
  unfold remainingPrize runPrize
  positivity

private theorem credits_step (k r : ℕ) (T : Tape) :
    credits e k r T ≤ credits e k (r+1) T := by
  induction T with
  | nil => exact le_rfl
  | cons w T ih =>
    simp only [credits,List.map_cons,List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    have hw : 0 ≤ runWeight w := by
      cases w with
      | nil => norm_num [runWeight,word]
      | cons b w => rcases weight_cases b w with h|h <;> rw [h]; positivity
    unfold allowance
    split_ifs with h h' h'
    · apply (continuation_optimal he he' hw _).2
      have hh := (continuation_optimal he he' hw r).1
      rw [show remainingPrize e r (runWeight w) = (remainingPrize e r (runWeight w) + remainingPrize e r (runWeight w))/2 by ring]
      exact .other hh hh
    · omega
    · exact remainingPrize_nonneg he he' hw _
    · exact le_rfl

private theorem fair_credits (m k r : ℕ) (a : Policy m r) (T : Tape) (hr : r ≤ k+1) :
    fair m (criticalPayoff e k) r a T ≤ credits e k r T := by
  induction r generalizing T with
  | zero =>
    unfold credits allowance
    simp [fair,remainingPrize,runWeight,criticalPayoff]
  | succ r ih =>
    obtain ⟨i,a,b⟩ := a
    rw [fair]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add
      (ih a (read T i true) (by omega)) (ih b (read T i false) (by omega))) (by norm_num)) ?_
    have hp : credits e k (r+1) (T[i.val]?.getD [] :: T.eraseIdx i) = credits e k (r+1) T := by
      by_cases h : i.val < T.length
      · rw [List.getElem?_eq_getElem h, Option.getD_some]
        exact ((List.getElem_cons_eraseIdx_perm h).map _).sum_eq
      · rw [List.getElem?_eq_none (by omega),Option.getD_none,List.eraseIdx_of_length_le (by omega)]
        simp [credits,allowance,show ¬ k+2 ≤ r+1 by omega]
    have hs (w : List Bool) : (allowance e k r (true::w) + allowance e k r (false::w))/2 =
        allowance e k (r+1) w := by
      cases w with
      | nil => simp [allowance,show ¬ k+2 ≤ r+1 by omega,show ¬ k+2 ≤ 1+r by omega]
      | cons c w =>
        have hu := weight_update c w
        cases c <;> simp only [Bool.not_true,Bool.not_false] at hu <;>
          simp only [allowance,List.length_cons,Nat.succ_add,hu.1,hu.2,remainingPrize_zero,
            remainingPrize_step] <;> split_ifs <;> first | omega | simp
    rw [← hp]
    have ht := credits_step he he' k r (T.eraseIdx i)
    simp only [read,credits,List.map_cons,List.sum_cons] at ht ⊢
    linarith only [ht,hs (T[i.val]?.getD [])]

omit he he' in
private theorem credits_zero (e : ℝ) (k r : ℕ) (T : Tape) (ht : flips T+r ≤ k+1) :
    credits e k r T = 0 := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    rw [show flips (w::T) = w.length + flips T by simp [flips]] at ht
    change allowance _ _ _ _ + credits _ _ _ _ = _
    rw [ih (by omega),allowance,ite_eq_right (by omega),zero_add]

theorem fair_after_hit (m k r : ℕ) (a : Policy m r) (T : Tape) (w : List Bool)
    (hw : w.length = k+2) (hw' : runWeight w = 2^(k+1)) (ht : flips T+r ≤ k+1) :
    fair m (criticalPayoff e k) r a (w::T) ≤ remainingPrize e r (2^(k+1)) := by
  refine (fair_credits he he' _ _ _ a _ (by omega)).trans_eq ?_
  change allowance _ _ _ _ + credits _ _ _ _ = _
  rw [credits_zero e k r T ht,allowance,ite_eq_left (by omega),hw',add_zero]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# First-hit income for a family of deadline probabilities
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Multiset Finset

def income (e : ℝ) (k r : ℕ) (p : ℕ → ℝ) :=
  p 0 * remainingPrize e r (2^(k+1)) +
  ∑ t ∈ range r, (p (t+1) - p t) * remainingPrize e (r-(t+1)) (2^(k+1))

theorem income_step (e : ℝ) (k r : ℕ) {f p q : ℕ → ℝ}
    (h₀ : f 0 = 0) (h : ∀ t, f (t+1) = (p t + q t)/2) :
    income e k (r+1) f = (income e k r p + income e k r q)/2 := by
  unfold income
  rw [h₀,zero_mul,zero_add,Finset.sum_range_succ',h,h₀,sub_zero,Nat.add_sub_cancel]
  have hs : (∑ i ∈ range r, (f (i+1+1) - f (i+1)) *
        remainingPrize e (r+1-(i+1+1)) (2^(k+1))) =
      ((∑ i ∈ range r, (p (i+1) - p i) * remainingPrize e (r-(i+1)) (2^(k+1))) +
       (∑ i ∈ range r, (q (i+1) - q i) * remainingPrize e (r-(i+1)) (2^(k+1))))/2 := by
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h,h,Nat.add_sub_add_right]
    ring
  rw [hs]
  ring

@[simp] theorem income_one (e : ℝ) (k r : ℕ) :
    income e k r (fun _ => 1) = remainingPrize e r (2^(k+1)) := by
  simp [income]

theorem Deadlines.weaken {k r L p} (h : Deadlines k r L p) (m : ℕ) :
    Deadlines k r (m ::ₘ L) p := by
  induction h with
  | terminal _ _ h₀ => exact .terminal _ _ h₀
  | fresh _ _ h₀ h hx hy =>
    rw [Multiset.cons_swap] at hx hy
    exact .fresh hx hy h₀ h
  | last _ h₀ h hx =>
    rw [Multiset.cons_swap]
    exact .last hx h₀ h
  | play _ _ h₀ h hx hy =>
    rw [Multiset.cons_swap] at hx ⊢
    exact .play hx hy h₀ h

def Budgeted (e : ℝ) (k r : ℕ) (L : Multiset ℕ) (x : ℝ) :=
  ∃ p, Deadlines k r L p ∧ x ≤ income e k r p

variable {e x y : ℝ} {k r n : ℕ} {L : Multiset ℕ}

theorem Budgeted.fresh (ha : Budgeted e k r (k ::ₘ L) x)
    (hb : Budgeted e k r (k ::ₘ L) y) : Budgeted e k (r+1) L ((x+y)/2) := by
  obtain ⟨p,hp,hx⟩ := ha
  obtain ⟨q,hq,hy⟩ := hb
  refine ⟨(fun | 0 => 0 | i+1 => (p i + q i)/2),.fresh hp hq rfl (fun _ _ => rfl),?_⟩
  rw [income_step e k r (p := p) (q := q) rfl (fun _ => rfl)]
  linarith only [hx,hy]

theorem Budgeted.idle (ha : Budgeted e k r L x)
    (hb : Budgeted e k r L y) : Budgeted e k (r+1) L ((x+y)/2) := by
  obtain ⟨p,hp,hx⟩ := ha
  obtain ⟨q,hq,hy⟩ := hb
  exact fresh ⟨p,hp.weaken _,hx⟩ ⟨q,hq.weaken _,hy⟩

theorem Budgeted.play (ha : Budgeted e k r (n ::ₘ L) x)
    (hb : Budgeted e k r L y) : Budgeted e k (r+1) ((n+1) ::ₘ L) ((x+y)/2) := by
  obtain ⟨p,hp,hx⟩ := ha
  obtain ⟨q,hq,hy⟩ := hb
  refine ⟨(fun | 0 => 0 | i+1 => (p i + q i)/2),.play hp hq rfl (fun _ _ => rfl),?_⟩
  rw [income_step e k r (p := p) (q := q) rfl (fun _ => rfl)]
  linarith only [hx,hy]

theorem Budgeted.last (ha : x ≤ remainingPrize e r (2^(k+1)))
    (hb : Budgeted e k r L y) : Budgeted e k (r+1) (0 ::ₘ L) ((x+y)/2) := by
  obtain ⟨q,hq,hy⟩ := hb
  refine ⟨(fun | 0 => 0 | i+1 => (1 + q i)/2),.last hq rfl (fun _ _ => rfl),?_⟩
  rw [income_step e k r (p := fun _ => 1) (q := q) rfl (fun _ => rfl), income_one]
  linarith only [ha,hy]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Every actual adaptive policy obeys the deadline bound
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Multiset

private def pending (k : ℕ) (T : Tape) :=
  ∀ w ∈ T, runWeight w = 0 ∨ w.length ≤ k+1

private def active (k : ℕ) (w : List Bool) : Option ℕ :=
  if w = [] ∨ runWeight w = 0 then none else some (k+1-w.length)

private def states (k : ℕ) (T : Tape) : Multiset ℕ := ↑(T.filterMap (active k))

private theorem states_cons (k : ℕ) (T : Tape) (s : Bool) (w : List Bool) :
    states k ((s::w)::T) = if runWeight (s::w) = 0 then states k T
    else (k-w.length) ::ₘ states k T := by
  by_cases h : runWeight (s::w) = 0 <;> simp [states,active,h]

private theorem pull_out (k r : ℕ) (T : Tape) (i : ℕ) (h : pending k T)
    (hf : flips T+(r+1) ≤ 2*k+3) :
    let w := T[i]?.getD []
    let U := T.eraseIdx i
    states k T = states k (w::U) ∧ pending k (w::U) ∧
    w.length + flips U + (r+1) ≤ 2*k+3 := by
  by_cases hi : i < T.length
  · have hp := List.getElem_cons_eraseIdx_perm hi
    simp only [List.getElem?_eq_getElem hi,Option.getD_some]
    refine ⟨Multiset.coe_eq_coe.mpr (hp.filterMap _).symm,
      (fun w hw => h w (hp.mem_iff.mp hw)),?_⟩
    have hh := (hp.map List.length).sum_eq
    simp only [List.map_cons,List.sum_cons] at hh
    unfold flips at *
    omega
  · simp only [List.getElem?_eq_none (by omega : T.length ≤ i),Option.getD_none,
      List.eraseIdx_of_length_le (by omega : T.length ≤ i)]
    refine ⟨by simp [states,active],?_,by simpa using hf⟩
    rw [pending,List.forall_mem_cons]
    exact ⟨.inr (by simp), h⟩

private theorem finish_miss (e : ℝ) (k : ℕ) (T : Tape) (h : pending k T) :
    criticalPayoff e k T = 0 := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    rw [pending,List.forall_mem_cons] at h
    change (if k+2 ≤ w.length then runPrize e (runWeight w) else 0) +
      criticalPayoff e k T = 0
    rw [ih h.2,add_zero]
    rcases h.1 with h|h
    · simp [h,runPrize]
    · rw [ite_eq_right (by omega)]

private theorem revisit_budget {e : ℝ} {k r m : ℕ} (T : Tape) (s : Bool) (w : List Bool)
    (a b : Policy m r)
    (hw : runWeight (s::w) = 0 ∨ (s::w).length ≤ k+1)
    (hf : (s::w).length + flips T + (r+1) ≤ 2*k+3)
    (ha : runWeight (s::s::w) = 0 ∨ (s::s::w).length ≤ k+1 →
      Budgeted e k r (states k ((s::s::w)::T))
        (fair m (criticalPayoff e k) r a ((s::s::w)::T)))
    (hb : Budgeted e k r (states k (((!s)::s::w)::T))
        (fair m (criticalPayoff e k) r b (((!s)::s::w)::T)))
    (he : 0 ≤ e) (he' : e < 1) :
    Budgeted e k (r+1) (states k ((s::w)::T))
      ((fair m (criticalPayoff e k) r a ((s::s::w)::T) +
        fair m (criticalPayoff e k) r b (((!s)::s::w)::T))/2) := by
  have hu := weight_update s w
  rw [states_cons,ite_eq_left hu.2] at hb
  rw [states_cons]
  by_cases hz : runWeight (s::w) = 0
  · have hx : runWeight (s::s::w) = 0 := by rw [hu.1,hz,mul_zero]
    specialize ha (.inl hx)
    rw [states_cons,ite_eq_left hx] at ha
    rw [ite_eq_left hz]
    exact ha.idle hb
  rw [ite_eq_right hz]
  have hw' := hw.resolve_left hz
  simp only [List.length_cons] at hw' hf
  by_cases h : w.length = k
  · rw [h,Nat.sub_self]
    apply Budgeted.last _ hb
    refine fair_after_hit he he' _ _ _ a T _ (by simp [h]) ?_ (by omega)
    rw [hu.1,(weight_cases s w).resolve_left hz,h,pow_succ']
  · specialize ha (.inr (by simp only [List.length_cons]; omega))
    rw [states_cons,ite_eq_right (by rw [hu.1]; exact mul_ne_zero (by norm_num) hz)] at ha
    rw [show k-w.length = k-(s::w).length+1 by simp only [List.length_cons]; omega]
    exact ha.play hb


private theorem budget_all {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (k m r : ℕ) (a : Policy m r) (T : Tape) (ht : pending k T)
    (hf : flips T + r ≤ 2*k+3) :
    Budgeted e k r (states k T) (fair m (criticalPayoff e k) r a T) := by
  induction r generalizing T with
  | zero =>
    rw [fair,finish_miss e k T ht]
    exact ⟨fun _ => 0,.terminal _ _ rfl,by simp [income]⟩
  | succ r ih =>
    obtain ⟨i,a,b⟩ := a
    obtain ⟨hs,hp,hl⟩ := pull_out k r T i ht hf
    rw [fair,hs]
    unfold read
    generalize T[i.val]?.getD [] = w at hp hl ⊢
    generalize T.eraseIdx i.val = U at hp hl ⊢
    rw [pending,List.forall_mem_cons] at hp
    have step (p : Policy m r) (c : Bool)
        (hc : runWeight (c::w) = 0 ∨ (c::w).length ≤ k+1) :
        Budgeted e k r (states k ((c::w)::U))
          (fair m (criticalPayoff e k) r p ((c::w)::U)) := by
      apply ih
      · rw [pending,List.forall_mem_cons]
        exact ⟨hc,hp.2⟩
      · rw [show flips ((c::w)::U) = w.length + 1 + flips U by simp [flips]]
        omega
    match w with
    | [] =>
      have ha := step a true (.inr (by simp))
      have hb := step b false (.inr (by simp))
      rw [states_cons,weight_one] at ha hb
      norm_num at ha hb
      rw [show states k ([]::U) = states k U by simp [states,active]]
      exact ha.fresh hb
    | true::w =>
      exact revisit_budget U true w a b hp.1 hl (step a true)
        (step b false (.inl (weight_update true w).2)) he he'
    | false::w =>
      rw [add_comm (fair _ _ _ a _)]
      exact revisit_budget U false w b a hp.1 hl (step b false)
        (step a true (.inl (weight_update false w).2)) he he'

theorem budget_empty {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (k m : ℕ) (a : Policy m m) (hm : m ≤ 2*k+3) :
    Budgeted e k m 0 (fair m (criticalPayoff e k) m a []) :=
  budget_all he he' k m m a [] (by simp [pending]) (by simpa [flips] using hm)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# An actual policy realizing the priority income

Starting fresh until a label is live, then reading that label to a mismatch,
and finally continuing the first long run is sufficient. The lower bound
holds even from states with additional labels in the background.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

/-- The state is either fresh or the unanimous current sign. Index 0 is
the most recently used label and m picks a fresh one. -/
def keepPolicy (m : ℕ) : (r : ℕ) → Option Bool → Policy m r
  | 0, _ => ()
  | r+1, none => (⟨m,by omega⟩,keepPolicy m r (some true),keepPolicy m r (some false))
  | r+1, some true => (0,keepPolicy m r (some true),keepPolicy m r none)
  | r+1, some false => (0,keepPolicy m r none,keepPolicy m r (some false))

private def Feasible (e : ℝ) (k m r : ℕ) (s : Option Bool) (T : Tape) (x : ℝ) :=
  x ≤ fair m (criticalPayoff e k) r (keepPolicy m r s) T

variable {e x y : ℝ} {k m r : ℕ} {T : Tape}

private theorem Feasible.revisit {s : Bool} {w : List Bool}
    (ha : Feasible e k m r (some s) ((s::s::w)::T) x)
    (hb : Feasible e k m r none (((!s)::s::w)::T) y) :
    Feasible e k m (r+1) (some s) ((s::w)::T) ((x+y)/2) := by
  unfold Feasible at *
  cases s with
  | true =>
    rw [keepPolicy, fair]
    exact div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)
  | false =>
    rw [keepPolicy, fair,add_comm x y]
    exact div_le_div_of_nonneg_right (add_le_add hb ha) (by norm_num)

private theorem Feasible.fresh (ht : T.length ≤ m)
    (ha : Feasible e k m r (some true) ([true]::T) x)
    (hb : Feasible e k m r (some false) ([false]::T) y) :
    Feasible e k m (r+1) none T ((x+y)/2) := by
  unfold Feasible at *
  rw [keepPolicy, fair]
  simp only [read,List.getElem?_eq_none ht,Option.getD_none,List.eraseIdx_of_length_le ht]
  exact div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)

variable (he : 0 ≤ e) (he' : e < 1)
include he he'

private theorem payoff_nonneg (k : ℕ) (T : Tape) : 0 ≤ criticalPayoff e k T := by
  induction T with
  | nil => exact le_rfl
  | cons w T ih =>
    change 0 ≤ (if k+2 ≤ w.length then runPrize e (runWeight w) else 0) +
      criticalPayoff e k T
    refine add_nonneg ?_ ih
    split
    · have hw : 0 ≤ runWeight w := by
        cases w with
        | nil => norm_num [runWeight,word]
        | cons b w => rcases weight_cases b w with h|h <;> rw [h]; positivity
      have := sub_pos.mpr he'
      unfold runPrize
      positivity
    · exact le_rfl

private theorem feasible_zero (k m r : ℕ) (T : Tape) (s : Option Bool) :
    Feasible e k m r s T 0 := by
  unfold Feasible
  induction r generalizing T s with
  | zero => exact payoff_nonneg he he' k T
  | succ r ih =>
    match s with
    | none | some true | some false =>
      rw [keepPolicy,fair]
      exact div_nonneg (add_nonneg (ih _ _) (ih _ _)) (by norm_num)

private theorem feasible_after_hit (k m r : ℕ) (T : Tape) (s : Bool)
    (w : List Bool) (hw : k+2 ≤ (s::w).length) :
    Feasible e k m r (some s) ((s::w)::T) (remainingPrize e r (runWeight (s::w))) := by
  induction r generalizing w with
  | zero =>
    change remainingPrize e 0 (runWeight (s::w)) ≤ criticalPayoff e k ((s::w)::T)
    rw [remainingPrize,pow_zero,pow_zero,one_mul,one_mul]
    change runPrize e (runWeight (s::w)) ≤
      (if k+2 ≤ (s::w).length then runPrize e (runWeight (s::w)) else 0) + criticalPayoff e k T
    rw [ite_eq_left hw]
    exact le_add_of_nonneg_right (payoff_nonneg he he' k T)
  | succ r ih =>
    rw [remainingPrize_step,← (weight_update s w).1, ← add_zero (remainingPrize _ _ _)]
    exact .revisit (ih _ (by simp only [List.length_cons] at *; omega))
      (feasible_zero he he' _ _ _ _ _)

private theorem feasible_priority (k m r : ℕ) :
    (∀ T : Tape, T.length + r ≤ m →
      Feasible e k m r none T (income e k r (fun t => priority k t none))) ∧
    (∀ (T : Tape) (s : Bool) (w : List Bool) (n : ℕ), (T.length+1) + r ≤ m →
      w.length + n = k → runWeight (s::w) ≠ 0 →
      Feasible e k m r (some s) ((s::w)::T) (income e k r (fun t => priority k t (some n)))) := by
  induction r with
  | zero =>
    constructor
    · intro T _
      simp only [income,priority,zero_mul,Finset.range_zero,Finset.sum_empty,zero_add]
      exact feasible_zero he he' _ _ _ _ _
    · intro T s w n _ _ _
      simp only [income,priority,zero_mul,Finset.range_zero,Finset.sum_empty,zero_add]
      exact feasible_zero he he' _ _ _ _ _
  | succ r ih =>
    constructor
    · intro T ht
      rw [income_step e k r (p := fun i => priority k i (some k))
        (q := fun i => priority k i (some k)) rfl (fun i => by rw [priority]; ring)]
      exact .fresh (by omega)
        (ih.2 T true [] k (by omega) (by simp) (by rw [weight_one]; norm_num))
        (ih.2 T false [] k (by omega) (by simp) (by rw [weight_one]; norm_num))
    · intro T s w n ht hn hw
      have hmiss := ih.1 (((!s)::s::w)::T) (by simp only [List.length_cons]; omega)
      cases n with
      | zero =>
        rw [income_step e k r (p := fun _ => 1)
          (q := fun i => priority k i none) rfl (fun _ => rfl), income_one]
        have ha := feasible_after_hit he he' k m r T s (s::w)
          (by simp only [List.length_cons]; omega)
        rw [(weight_update s w).1,(weight_cases s w).resolve_left hw,
          show w.length = k by omega, ← pow_succ'] at ha
        exact ha.revisit hmiss
      | succ n =>
        rw [income_step e k r (p := fun i => priority k i (some n))
          (q := fun i => priority k i none) rfl (fun _ => rfl)]
        exact .revisit (ih.2 T s (s::w) n (by omega) (by simp only [List.length_cons]; omega)
          (by rw [(weight_update s w).1]; exact mul_ne_zero (by norm_num) hw)) hmiss

theorem keep_lower (k m : ℕ) :
    income e k m (fun t => priority k t none) ≤
      fair m (criticalPayoff e k) m (keepPolicy m m none) [] :=
  (feasible_priority he he' k m m).1 [] (by simp)

theorem priority_lower (k m : ℕ) :
    ∃ a : Policy m m, income e k m (fun t => priority k t none) ≤
      fair m (criticalPayoff e k) m a [] :=
  ⟨keepPolicy m m none, keep_lower he he' k m⟩

end ThresholdHC.SharpConstants.Sparse
end
