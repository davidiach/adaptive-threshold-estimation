import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rare deterministic coins. Exact value of the short fair-tape experiment

In the fair reference experiment the signed likelihood difference D is the sum
of the signed live contributions. A fresh bit adds ±2. Revisiting a live coin
doubles its contribution or deletes it, each with probability one half. This
game computes the terminal second moment directly. It includes a separate
continuation for each outcome and allows arbitrary permutation of the live
labels before any move. An idle move permits both reads of mixed coins and
padding a stopped rule. No fixed cap on the number of labels is needed.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

/-- Attainable expectations of the terminal D², with r flips remaining.
Each list entry is the signed contribution of a live coin, ±2^n for n≥1
unanimous bits. The two branches can follow different adaptive strategies. -/
inductive Outcome : ℕ → List ℝ → ℝ → Prop
  | terminal (L : List ℝ) : Outcome 0 L (L.sum ^ 2)
  | idle {r L x y} : Outcome r L x → Outcome r L y → Outcome (r+1) L ((x+y)/2)
  | fresh {r L x y} : Outcome r (2::L) x → Outcome r ((-2)::L) y → Outcome (r+1) L ((x+y)/2)
  | revisit {r L d x y} : Outcome r ((2*d)::L) x → Outcome r L y →
      Outcome (r+1) (d::L) ((x+y)/2)
  | permute {r L M x} : List.Perm L M → Outcome r L x → Outcome r M x

def V (r : ℕ) : ℝ := 12/5 * (2^r - 1) + 16/15 * (1 - (-1/2 : ℝ)^r)

def F (r : ℕ) (d : ℝ) : ℝ := d^2 * (2^r - 1) - 8/5 * (2^r - (-1/2 : ℝ)^r)

def potential (r : ℕ) (L : List ℝ) : ℝ := L.sum^2 + V r + (L.map (F r)).sum

private theorem powers (r : ℕ) : |(-1/2 : ℝ)^r| ≤ (2:ℝ)^r := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _

theorem V_step (r : ℕ) : V r ≤ V (r+1) := by
  unfold V
  rw [pow_succ, pow_succ (-1/2:ℝ)]
  linarith only [(abs_le.mp (powers r)).1, show (0:ℝ) ≤ 2^r by positivity]

theorem F_step (r : ℕ) {d : ℝ} (hd : 4 ≤ d^2) : F r d ≤ F (r+1) d := by
  unfold F
  rw [pow_succ _ r, pow_succ (-1/2:ℝ)]
  linarith only [(abs_le.mp (powers r)).2, mul_le_mul_of_nonneg_right hd
    (show (0:ℝ) ≤ 2^r by positivity)]

private theorem sum_step (r : ℕ) {L : List ℝ} (h : ∀ d ∈ L, 4 ≤ d^2) :
    (L.map (F r)).sum ≤ (L.map (F (r+1))).sum := by
  induction L with
  | nil => exact le_rfl
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (F_step r (h d (by simp))) (ih fun a ha => h a (by simp [ha]))

theorem fresh_step (r : ℕ) (L : List ℝ) :
    (potential r (2::L) + potential r ((-2)::L)) / 2 =
      L.sum^2 + V (r+1) + (L.map (F r)).sum := by
  simp only [potential, List.sum_cons, List.map_cons]
  unfold V F
  rw [pow_succ _ r, pow_succ (-1/2:ℝ)]
  ring

theorem revisit_step (r : ℕ) (L : List ℝ) (d : ℝ) :
    (potential r ((2*d)::L) + potential r L) / 2 =
      (d + L.sum)^2 + V (r+1) + (F (r+1) d + (L.map (F r)).sum) := by
  simp only [potential, List.sum_cons, List.map_cons]
  unfold V F
  rw [pow_succ _ r, pow_succ (-1/2:ℝ)]
  ring

private theorem potential_zero (L : List ℝ) : potential 0 L = L.sum^2 := by
  have he : (L.map (F 0)).sum = 0 := by
    induction L with
    | nil => rfl
    | cons d L ih =>
      rw [List.map_cons, List.sum_cons, ih]
      norm_num [F]
  rw [potential, he]
  norm_num [V]

/-- Every interleaving and every stopping choice obeys the envelope. -/
theorem Outcome.bound {r : ℕ} {L : List ℝ} {x : ℝ} (t : Outcome r L x)
    (h : ∀ d ∈ L, 4 ≤ d^2) : x ≤ potential r L := by
  induction t with
  | terminal L => rw [potential_zero]
  | @idle r L x y _ _ hx hy =>
    have hu : potential r L ≤ potential (r+1) L :=
      add_le_add (add_le_add_right (V_step r) _) (sum_step r h)
    linarith only [hx h, hy h, hu]
  | @fresh r L x y _ _ hx hy =>
    have ha := hx (by rw [List.forall_mem_cons]; exact ⟨by norm_num, h⟩)
    have hb := hy (by rw [List.forall_mem_cons]; exact ⟨by norm_num, h⟩)
    refine le_trans (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)) ?_
    rw [fresh_step, potential]
    exact add_le_add_right (sum_step r h) _
  | @revisit r L d x y _ _ hx hy =>
    simp only [List.forall_mem_cons] at h
    have ha := hx (by
      rw [List.forall_mem_cons]
      exact ⟨by linarith only [h.1], h.2⟩)
    have hb := hy h.2
    refine le_trans (div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num)) ?_
    rw [revisit_step, potential, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add_right (add_le_add_right (sum_step r h.2) _) _
  | @permute r L M x hp _ ih =>
    have he : potential r L = potential r M := by
      rw [potential, potential, hp.sum_eq, (hp.map (F r)).sum_eq]
    rw [← he]
    exact ih fun d hd => h d (hp.mem_iff.mp hd)

/-- With no live label start fresh. With a single live label keep using it
until a mismatch. This realizes the envelope for every remaining horizon. -/
theorem keep_until_change (r : ℕ) :
    Outcome r [] (potential r []) ∧ ∀ d, Outcome r [d] (potential r [d]) := by
  induction r with
  | zero =>
    simp only [potential_zero]
    exact ⟨.terminal [], fun d => .terminal [d]⟩
  | succ r ih =>
    constructor
    · have he := Outcome.fresh (ih.2 2) (ih.2 (-2))
      rw [fresh_step] at he
      exact he
    · intro d
      have he := Outcome.revisit (ih.2 (2*d)) ih.1
      rw [revisit_step] at he
      exact he

theorem optimal_second_moment (m : ℕ) : IsGreatest {x : ℝ | Outcome m [] x} (V m) := by
  have he : potential m [] = V m := by simp [potential]
  constructor
  · rw [← he]
    exact (keep_until_change m).1
  · intro x hx
    rw [← he]
    exact Outcome.bound hx (by simp)

theorem twelve : V 12 / 4 = 2516241 / 1024 := by norm_num [V]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Interchange proof for every deadline

The target is k+2 unanimous bits on one label. A live coin with n+1 further
matching bits required is recorded as n. Fresh becomes k, a mismatch removes
the label, a match decrements its entry or completes a run. Thus the longest
run is represented by a minimum entry in a multiset.

`Hit` records the probability of hitting the target by the deadline for each
adaptive policy. It permits different continuations for the two first signs.
The interchange lemma moves a longest run before a shorter run or a fresh
draw. This proves simultaneous optimality of the keep-until-change rule for
*all* deadlines, without restricting how many labels a competitor can save.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Multiset

inductive Hit (k : ℕ) : ℕ → Multiset ℕ → ℝ → Prop
  | terminal (L : Multiset ℕ) : Hit k 0 L 0
  | fresh {r L x y} : Hit k r (k ::ₘ L) x → Hit k r (k ::ₘ L) y → Hit k (r+1) L ((x+y)/2)
  | last {r L x} : Hit k r L x → Hit k (r+1) (0 ::ₘ L) ((1+x)/2)
  | play {r L n x y} : Hit k r (n ::ₘ L) x → Hit k r L y →
      Hit k (r+1) ((n+1) ::ₘ L) ((x+y)/2)

variable {k r n : ℕ} {L : Multiset ℕ} {x y : ℝ}

theorem Hit.zero (h : Hit k 0 L x) : x = 0 := by cases h; rfl

/-- Ignoring an extra available label is always possible. -/
theorem Hit.weaken (h : Hit k r L x) (m : ℕ) : Hit k r (m ::ₘ L) x := by
  induction h with
  | terminal => exact .terminal _
  | fresh _ _ hx hy =>
    rw [cons_swap] at hx hy
    exact .fresh hx hy
  | last _ hx =>
    rw [cons_swap]
    exact .last hx
  | play _ _ hx hy =>
    rw [cons_swap] at hx ⊢
    exact .play hx hy

/-- A wasted read of a mixed label can be simulated by a fresh bit whose
label is subsequently ignored. This includes padding after early stopping. -/
theorem Hit.idle (hx : Hit k r L x) (hy : Hit k r L y) : Hit k (r+1) L ((x+y)/2) :=
  .fresh (hx.weaken _) (hy.weaken _)

/-- Continuation after a matching bit. -/
def Match (k r n : ℕ) (L : Multiset ℕ) (x : ℝ) : Prop :=
  match n with
  | 0 => x = 1
  | n+1 => Hit k r (n ::ₘ L) x

theorem Match.fresh (hx : Match k r n (k ::ₘ L) x) (hy : Match k r n (k ::ₘ L) y) :
    Match k (r+1) n L ((x+y)/2) := by
  cases n with
  | zero =>
    simp only [Match] at *
    linarith
  | succ n =>
    simp only [Match] at *
    rw [cons_swap] at hx hy
    exact .fresh hx hy

theorem Match.play {m : ℕ} (hx : Match k r n (m ::ₘ L) x) (hy : Match k r n L y) :
    Match k (r+1) n ((m+1) ::ₘ L) ((x+y)/2) := by
  cases n with
  | zero =>
    simp only [Match] at *
    linarith
  | succ n =>
    simp only [Match] at *
    rw [cons_swap] at hx ⊢
    exact .play hx hy

private theorem initial (k n : ℕ) (L : Multiset ℕ) {x : ℝ} (hx : x = 0) :
    ∃ a b, Match k 0 n L a ∧ Hit k 0 L b ∧ x ≤ (a+b)/2 := by
  cases n with
  | zero => exact ⟨1, 0, rfl, .terminal _, by linarith⟩
  | succ n => exact ⟨0, 0, Hit.terminal _, .terminal _, by linarith⟩

/-- First action interchange. The desired run can be tried before any
strictly shorter run. If it would have tied another run, the two labels
are indistinguishable as multiset states. -/
theorem prioritize (r : ℕ) (h : Hit k (r+1) (n ::ₘ L) x) (hk : n ≤ k)
    (hl : ∀ i ∈ L, n ≤ i) :
    ∃ a b, Match k r n L a ∧ Hit k r L b ∧ x ≤ (a+b)/2 := by
  induction r using Nat.strong_induction_on generalizing L x with
  | h r ih =>
    generalize he : n ::ₘ L = M at h
    cases h with
    | @fresh _ M x y hx hy =>
      subst M
      rw [cons_swap] at hx hy
      cases r with
      | zero => exact initial k n L (by rw [hx.zero, hy.zero]; norm_num)
      | succ r =>
        have hl' : ∀ i ∈ k ::ₘ L, n ≤ i := by
          intro i hi
          rcases mem_cons.mp hi with rfl|hi
          · exact hk
          · exact hl i hi
        obtain ⟨a,b,ha,hb,hx'⟩ := ih r (by omega) hx hl'
        obtain ⟨c,d,hc,hd,hy'⟩ := ih r (by omega) hy hl'
        exact ⟨_, _, ha.fresh hc, .fresh hb hd, by linarith only [hx',hy']⟩
    | @last _ M x hx =>
      rcases cons_eq_cons.mp he with ⟨rfl,rfl⟩ | ⟨hne,T,rfl,_⟩
      · exact ⟨1, x, rfl, hx, le_rfl⟩
      · have := hl 0 (by simp)
        omega
    | @play _ M m x y hx hy =>
      rcases cons_eq_cons.mp he with ⟨rfl,rfl⟩ | ⟨hne,T,rfl,rfl⟩
      · exact ⟨x, y, hx, hy, le_rfl⟩
      rw [cons_swap] at hx
      cases r with
      | zero => exact initial k n _ (by rw [hx.zero, hy.zero]; norm_num)
      | succ r =>
        have ht : ∀ i ∈ T, n ≤ i := fun i hi => hl i (mem_cons_of_mem hi)
        have hm : n ≤ m := by have := hl (m+1) (by simp); omega
        have hl' : ∀ i ∈ m ::ₘ T, n ≤ i := by
          intro i hi
          rcases mem_cons.mp hi with rfl|hi
          · exact hm
          · exact ht i hi
        obtain ⟨a,b,ha,hb,hx'⟩ := ih r (by omega) hx hl'
        obtain ⟨c,d,hc,hd,hy'⟩ := ih r (by omega) hy ht
        exact ⟨_, _, ha.play hc, .play hb hd, by linarith only [hx',hy']⟩

/-- Hit probabilities of the proposed policy with either no label or a
single live label. -/
def priority (k : ℕ) : ℕ → Option ℕ → ℝ
  | 0, _ => 0
  | r+1, none => priority k r (some k)
  | r+1, some 0 => (1 + priority k r none) / 2
  | r+1, some (n+1) => (priority k r (some n) + priority k r none) / 2

theorem priority_attains (k r : ℕ) :
    Hit k r 0 (priority k r none) ∧ ∀ n, Hit k r {n} (priority k r (some n)) := by
  induction r with
  | zero => exact ⟨.terminal _, fun _ => .terminal _⟩
  | succ r ih =>
    constructor
    · have h := Hit.fresh (L := 0) (ih.2 k) (ih.2 k)
      rw [show ∀ x : ℝ, (x+x)/2 = x by intro; ring] at h
      exact h
    · rintro (_|n)
      · exact .last ih.1
      · exact .play (ih.2 n) ih.1

theorem priority_upper (k r : ℕ) :
    (∀ x, Hit k r 0 x → x ≤ priority k r none) ∧
    ∀ n, n ≤ k → ∀ x, Hit k r {n} x → x ≤ priority k r (some n) := by
  induction r with
  | zero =>
    constructor
    · intro x hx; exact hx.zero.le
    · intro n _ x hx; exact hx.zero.le
  | succ r ih =>
    constructor
    · intro x hx
      generalize he : (0 : Multiset ℕ) = M at hx
      cases hx with
      | @fresh _ M x y hx hy =>
        subst M
        rw [priority]
        linarith only [ih.2 k le_rfl x hx, ih.2 k le_rfl y hy]
      | last | play => simp at he
    · intro n hn x hx
      obtain ⟨a,b,ha,hb,he⟩ := prioritize (L := 0) r hx hn (by simp)
      have hd := ih.1 b hb
      cases n with
      | zero =>
        rw [priority]
        simp only [Match] at ha
        linarith only [he,hd,ha]
      | succ n =>
        rw [priority]
        have hc := ih.2 n (by omega) a ha
        linarith only [he,hd,hc]

theorem optimal_hit (k r : ℕ) :
    IsGreatest {x : ℝ | Hit k r 0 x} (priority k r none) :=
  ⟨(priority_attains k r).1, fun _ h => (priority_upper k r).1 _ h⟩

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Ordered binary trees and word likelihoods

The list of labels is kept in most-recently-used order. An index past the
list starts a fresh label. At cap m the indices 0 through m always suffice,
even when the branches choose different labels. A tape records the bits on
each label in reverse order. The statistics below depend only on these
per-label words. Choices of labels can depend on the entire bit history.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

abbrev Tape := List (List Bool)

def read (T : Tape) (i : ℕ) (b : Bool) : Tape :=
  (b :: T[i]?.getD []) :: T.eraseIdx i

def Policy (m : ℕ) : ℕ → Type
  | 0 => Unit
  | r+1 => Fin (m+1) × Policy m r × Policy m r

theorem policies (m r : ℕ) : Finite (Policy m r) := by
  induction r with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ r ih =>
    let _ := ih
    exact inferInstanceAs (Finite (Fin (m+1) × Policy m r × Policy m r))

/-- Average with independent fair bits. -/
def fair (m : ℕ) (f : Tape → ℝ) : (r : ℕ) → Policy m r → Tape → ℝ
  | 0, _, T => f T
  | r+1, (i,a,b), T =>
    (fair m f r a (read T i true) + fair m f r b (read T i false))/2

/-- Single coin word likelihood ratio against independent fair bits,
given signed gap d. -/
def word (d : ℝ) : List Bool → ℝ
  | [] => 1
  | true :: w => (1 + 2*d) * word d w
  | false :: w => (1 - 2*d) * word d w

def diff (w : List Bool) : ℝ := word (1/2) w - word (-1/2) w

def D (T : Tape) : ℝ := (T.map diff).sum

def live (T : Tape) : List ℝ := (T.map diff).filter (fun x => decide (x ≠ 0))

theorem live_cons (w : List Bool) (T : Tape) : live (w::T) =
    if diff w = 0 then live T else diff w :: live T := by
  by_cases h : diff w = 0 <;> simp [live,h]

theorem live_sum (T : Tape) : (live T).sum = D T := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    rw [live_cons]
    split <;> simp_all [D]

theorem live_permutation (T : Tape) (i : ℕ) :
    List.Perm (live (T[i]?.getD [] :: T.eraseIdx i)) (live T) := by
  by_cases h : i < T.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact ((List.getElem_cons_eraseIdx_perm h).map diff).filter _
  · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.eraseIdx_of_length_le (by omega)]
    simp [live_cons, diff, word]

private theorem diff_update (b : Bool) (w : List Bool) :
    diff (b::b::w) = 2 * diff (b::w) ∧ diff ((!b)::b::w) = 0 := by
  cases b <;> norm_num [diff,word]

private theorem after_revisit {r : ℕ} {T : Tape} {w : List Bool} {b : Bool} {x y : ℝ}
    (hx : Outcome r (live ((b::b::w)::T)) x) (hy : Outcome r (live (((!b)::b::w)::T)) y) :
    Outcome (r+1) (live ((b::w)::T)) ((x+y)/2) := by
  rw [live_cons, (diff_update b w).1] at hx
  rw [live_cons, (diff_update b w).2, ite_eq_left rfl] at hy
  rw [live_cons]
  by_cases h : diff (b::w) = 0
  · simp [h] at hx ⊢
    exact .idle hx hy
  · simp [h] at hx ⊢
    exact .revisit hx hy

private theorem next_outcome {r : ℕ} {T : Tape} {w : List Bool} {x y : ℝ}
    (hx : Outcome r (live ((true::w)::T)) x) (hy : Outcome r (live ((false::w)::T)) y) :
    Outcome (r+1) (live (w::T)) ((x+y)/2) := by
  match w with
  | [] =>
    rw [live_cons] at hx hy ⊢
    norm_num [diff, word] at hx hy ⊢
    exact .fresh hx hy
  | true::w => exact after_revisit hx hy
  | false::w =>
    rw [add_comm x y]
    exact after_revisit hy hx

theorem fair_outcome (m r : ℕ) (a : Policy m r) (T : Tape) :
    Outcome r (live T) (fair m (fun U => D U ^ 2) r a T) := by
  induction r generalizing T with
  | zero =>
    rw [fair, ← live_sum]
    exact .terminal _
  | succ r ih =>
    obtain ⟨i,a,b⟩ := a
    rw [fair]
    exact .permute (live_permutation T i) (next_outcome
      (ih a (read T i true)) (ih b (read T i false)))

theorem fair_bound (m r : ℕ) (a : Policy m r) :
    fair m (fun U => D U ^ 2) r a [] ≤ V r :=
  (optimal_second_moment r).2 (fair_outcome m r a [])

/-- Every value of the envelope on an empty or single-live-label state can
be attained by an actual finite binary tree, even if the tape has spent
labels. The live label, when present, is in front. -/
theorem fair_attains (m r : ℕ) :
    (∀ T : Tape, T.length + r ≤ m → live T = [] →
      ∃ a : Policy m r, fair m (fun U => D U ^ 2) r a T = potential r []) ∧
    (∀ (T : Tape) (w : List Bool), (w::T).length + r ≤ m → live T = [] → diff w ≠ 0 →
      ∃ a : Policy m r, fair m (fun U => D U ^ 2) r a (w::T) = potential r [diff w]) := by
  induction r with
  | zero =>
    constructor
    · intro T _ ht
      refine ⟨(), ?_⟩
      change D T ^ 2 = _
      rw [← live_sum, ht]
      norm_num [potential,V]
    · intro T w _ ht hw
      refine ⟨(), ?_⟩
      change D (w::T) ^ 2 = _
      rw [← live_sum, live_cons, ite_eq_right hw, ht]
      norm_num [potential,V,F]
  | succ r ih =>
    constructor
    · intro T ht hl
      have ha : diff [true] = 2 := by norm_num [diff,word]
      have hb : diff [false] = -2 := by norm_num [diff,word]
      obtain ⟨a,ea⟩ := ih.2 T [true] (by simp; omega) hl (by rw [ha]; norm_num)
      obtain ⟨b,eb⟩ := ih.2 T [false] (by simp; omega) hl (by rw [hb]; norm_num)
      refine ⟨(⟨m, by omega⟩,a,b), ?_⟩
      rw [fair]
      simp only [read, List.getElem?_eq_none (show T.length ≤ m by omega), Option.getD_none,
        List.eraseIdx_of_length_le (show T.length ≤ m by omega), ea, eb, ha, hb]
      exact fresh_step r []
    · intro T w ht hl hw
      cases w with
      | nil => simp [diff,word] at hw
      | cons s w =>
        have hu := diff_update s w
        simp only [List.length_cons] at ht
        obtain ⟨a,ea⟩ := ih.2 T (s::s::w) (by simp; omega) hl (by rw [hu.1]; exact mul_ne_zero (by norm_num) hw)
        obtain ⟨b,eb⟩ := ih.1 (((!s)::s::w)::T) (by simp; omega)
          (by rw [live_cons, ite_eq_left hu.2, hl])
        rw [hu.1] at ea
        cases s with
        | true =>
          refine ⟨(0,a,b), ?_⟩
          rw [fair]
          change (fair m _ _ a ((true::true::w)::T) + fair m _ _ b ((false::true::w)::T))/2 = _
          simp only [Bool.not_true] at eb
          rw [ea, eb]
          exact revisit_step r [] _
        | false =>
          refine ⟨(0,b,a), ?_⟩
          rw [fair, add_comm]
          change (fair m _ _ a ((false::false::w)::T) + fair m _ _ b ((true::false::w)::T))/2 = _
          simp only [Bool.not_false] at eb
          rw [ea, eb]
          exact revisit_step r [] _

theorem optimal_fair_policy (m : ℕ) :
    IsGreatest (Set.range fun a : Policy m m => fair m (fun U => D U ^ 2) m a []) (V m) := by
  obtain ⟨a,ha⟩ := (fair_attains m m).1 [] (by simp) rfl
  refine ⟨⟨a, by simpa [potential] using ha⟩, ?_⟩
  rintro _ ⟨b,rfl⟩
  exact fair_bound _ _ _

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. The smooth expected-work inequality

This verifies the slope comparison for every real argument and integrates
it along all admissible linear segments. In particular the left-endpoint
weight can be used without a discretization error in this deterministic step.
The stochastic changes of measure and the maximal inequalities are separate.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Real Set

/-- Cost with a reveal on flip n+2. -/
theorem reveal_cost (n : ℕ) :
    1 + 2 * ∑ i ∈ Finset.range (n+1), (1/2:ℝ)^(i+1) = 3 - (1/2:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ _ (n+1), pow_succ _ (n+1), pow_succ _ n]
    linarith only [ih]

def phi (c v : ℝ) : ℝ := c / 8 * log (1 + 4 * sinh v ^ 2)

def slope (x : ℝ) : ℝ := x / (1 + 3*x^2)

theorem phi_derivative (c v : ℝ) : HasDerivAt (phi c) (c * slope (tanh v)) v := by
  have hd := (((((Real.hasDerivAt_sinh v).pow 2).const_mul 4).const_add 1).log
    (show 1+4*sinh v^2 ≠ 0 by positivity)).const_mul (c/8)
  convert hd using 1
  · rfl
  simp only [Pi.pow_apply]
  unfold slope
  rw [tanh_eq_sinh_div_cosh]
  have hc := cosh_pos v
  field_simp
  ring_nf
  simp only [Real.cosh_sq v]
  ring

theorem slope_bound (x : ℝ) : 3 * |slope x| ≤ 1 := by
  rw [slope, abs_div, abs_of_pos (show 0 < 1 + 3*x^2 by positivity),
    ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2 * |x| - 1), sq_abs x]

theorem phi_slope_bound {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 3) (v : ℝ) :
    |deriv (phi c) v| ≤ 1 := by
  rw [(phi_derivative c v).deriv, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans (slope_bound _)

theorem slope_error {x : ℝ} (hx : x^2 ≤ 1) : |x*(1-x^2) - slope x| ≤ x^2 := by
  have hd : 0 < 1 + 3*x^2 := by positivity
  have he : x*(1-x^2) - slope x = x^2 * x * (2-3*x^2) / (1+3*x^2) := by
    unfold slope
    field_simp
    ring
  have hb : |2 - 3*x^2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hx, sq_nonneg x]
  rw [he, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg _), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  nlinarith only [sq_nonneg (|x|-1), sq_abs x, sq_nonneg x]

/-- Every possible direction of a step, including both sign choices. -/
theorem slope_inequality {x s : ℝ} (hx : x^2 ≤ 1) (hs : |s| ≤ 1) :
    (1-x^2) * (1+s*x) ≤ 1 + s * slope x := by
  have h : s * (x*(1-x^2) - slope x) ≤ x^2 := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (slope_error hx)
  linarith only [h]

def survival (u v : ℝ) : ℝ := exp (-u) * cosh v
def gain (u v : ℝ) : ℝ := 1 - exp (-u) / cosh v

theorem survival_le (u v : ℝ) {s t : ℝ} (hs : |s| ≤ 1) (ht : 0 ≤ t) :
    survival (u+t) (v+s*t) ≤ survival u v := by
  have hf (a b : ℝ) : survival a b = (exp (-a+b) + exp (-a+ -b))/2 := by
    rw [survival, Real.cosh_eq, Real.exp_add, Real.exp_add]
    ring
  rw [hf, hf]
  have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp hs).1 ht
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hs).2 ht
  exact div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr (by linarith))
    (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem deriv_gain (u v s t : ℝ) :
    HasDerivAt (fun x => gain (u+x) (v+s*x))
      (survival (u+t) (v+s*t) * ((1-tanh (v+s*t)^2) * (1+s*tanh (v+s*t)))) t := by
  have hd := (((((hasDerivAt_id' t).const_add u).neg.exp).div
    (((hasDerivAt_id' t).const_mul s).const_add v).cosh (cosh_pos _).ne')).const_sub 1
  convert hd using 1
  · rfl
  simp only [Pi.neg_apply]
  unfold survival
  simp only [Real.tanh_eq_sinh_div_cosh]
  have hc := cosh_pos (v+s*t)
  have he : 1 - (sinh (v+s*t) / cosh (v+s*t))^2 = 1 / cosh (v+s*t)^2 := by
    rw [div_pow]
    field_simp
    linarith only [Real.cosh_sq_sub_sinh_sq (v+s*t)]
  rw [he]
  field_simp
  ring

/-- Integrated deterministic dual bound, with the original left endpoint
survival weight. It holds for every nonnegative step size. -/
theorem segment_bound (u v : ℝ) {s c t : ℝ} (hs : |s| ≤ 1) (hc : 0 < c) (ht : 0 ≤ t) :
    gain (u+t) (v+s*t) - gain u v ≤
      survival u v * (t + (phi c (v+s*t) - phi c v) / c) := by
  let f := fun y : ℝ => gain (u+y) (v+s*y) -
    survival u v * (y + (phi c (v+s*y) - phi c v) / c)
  have hd (y : ℝ) : HasDerivAt f
      (survival (u+y) (v+s*y) * ((1-tanh (v+s*y)^2) * (1+s*tanh (v+s*y))) -
        survival u v * (1 + s * slope (tanh (v+s*y)))) y := by
    have hh := (phi_derivative c (v+s*y)).comp y (((hasDerivAt_id' y).const_mul s).const_add v)
    convert (deriv_gain u v s y).sub (((hasDerivAt_id' y).add
      ((hh.sub_const (phi c v)).div_const c)).const_mul (survival u v)) using 1
    · rfl
    field_simp
  have hf : Differentiable ℝ f := fun y => (hd y).differentiableAt
  have hanti : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hd y).deriv, sub_nonpos]
    have h₀ : 0 ≤ 1 + s * tanh (v+s*y) := by
      have hh : |s * tanh (v+s*y)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (abs_tanh_lt_one _).le
      linarith only [(abs_le.mp hh).1]
    have h₁ := mul_nonneg (sub_nonneg.mpr (tanh_sq_lt_one (v+s*y)).le) h₀
    exact (mul_le_mul_of_nonneg_right (survival_le u v hs hy') h₁).trans
      (mul_le_mul_of_nonneg_left (slope_inequality (tanh_sq_lt_one _).le hs)
        (mul_nonneg (exp_pos _).le (cosh_pos _).le))
  have he := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [f, add_zero, mul_zero, sub_self, zero_div, sub_zero] at he
  linarith only [he]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. First-hit probabilities and the transition series

The renewal identity follows from the optimal policy for each finite horizon.
We use k+2 as the target length. In the window k+2 ≤ m < 2(k+2) two
completed runs are impossible. The expression for every deadline in that
window gives the coefficient of each possible first hit.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

def renewal (j : ℕ) : ℝ := (1 + 2*(-1/2:ℝ)^j)/3

theorem renewal_step (j : ℕ) : renewal (j+1) = (1 - renewal j)/2 := by
  unfold renewal
  rw [pow_succ]
  ring

theorem renewal_range (j : ℕ) : 0 ≤ renewal j ∧ renewal j ≤ 1 := by
  induction j with
  | zero => norm_num [renewal]
  | succ j ih =>
    rw [renewal_step]
    constructor <;> linarith only [ih.1, ih.2]

theorem too_short (k r : ℕ) :
    (r ≤ k+1 → priority k r none = 0) ∧
    ∀ n, n ≤ k → r ≤ n → priority k r (some n) = 0 := by
  induction r with
  | zero => exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  | succ r ih =>
    constructor
    · intro hr
      exact ih.2 k le_rfl (by omega)
    · rintro (_|n) hn hr
      · omega
      rw [priority, ih.2 n (by omega) (by omega), ih.1 (by omega)]
      norm_num

private def onMatch (k r : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => priority k r (some n)

private theorem next_match (k r n : ℕ) :
    priority k (r+1) (some n) = (onMatch k r n + priority k r none)/2 := by
  cases n <;> rfl

private theorem telescopes (k r n : ℕ) :
    onMatch k (r+n) n - priority k (r+n) (some n) =
      (1/2:ℝ)^n * (1 - priority k r (some 0)) := by
  induction n with
  | zero => simp [onMatch]
  | succ n ih =>
    rw [onMatch, Nat.add_assoc r n 1 |>.symm, next_match k (r+n) n, priority, pow_succ]
    linarith only [ih]

private theorem recurrence (k r : ℕ) :
    2 * priority k (r+k+2) none = priority k (r+k+1) none + priority k (r+k) none +
      (1/2:ℝ)^k * (1 - priority k r (some 0)) := by
  change 2 * priority k (r+k+1) (some k) =
    priority k (r+k) (some k) + priority k (r+k) none + _
  rw [next_match]
  linarith only [telescopes k r k]

theorem first_hit (k j : ℕ) (hj : j ≤ k+1) :
    priority k (j+k+2) none - priority k (j+k+1) none =
      renewal j * (1/2:ℝ)^(k+1) := by
  induction j with
  | zero =>
    have he := recurrence k 0
    rw [zero_add, (too_short k (k+1)).1 le_rfl,
      (too_short k k).1 (by omega), show priority k 0 (some 0) = 0 from rfl] at he
    rw [zero_add, (too_short k (k+1)).1 le_rfl, renewal, pow_zero, pow_succ _ k]
    linarith only [he]
  | succ j ih =>
    have he := recurrence k (j+1)
    rw [show priority k (j+1) (some 0) = (1 + priority k j none) / 2 from rfl,
      (too_short k j).1 (by omega),
      show j+1+k = j+k+1 by omega] at he
    rw [show j.succ+k = j+k+1 by omega, renewal_step]
    specialize ih (by omega)
    rw [pow_succ _ k] at ih ⊢
    linarith only [he, ih]

/-- At every m in the transition window, the optimal probability of hitting
a run of length k+2 is the renewal sum (here m = j+k+2). -/
theorem hit_formula (k j : ℕ) (hj : j ≤ k+1) :
    IsGreatest {x : ℝ | Hit k (j+k+2) 0 x}
      ((∑ i ∈ Finset.range (j+1), renewal i) * (1/2:ℝ)^(k+1)) := by
  have he : priority k (j+k+2) none =
      (∑ i ∈ Finset.range (j+1), renewal i) * (1/2:ℝ)^(k+1) := by
    induction j with
    | zero =>
      have h := first_hit k 0 hj
      rw [zero_add, (too_short k (k+1)).1 le_rfl, sub_zero] at h
      simpa using h
    | succ j ih =>
      have h := first_hit k (j+1) hj
      rw [show j+1+k+1 = j+k+2 by omega] at h
      rw [Finset.sum_range_succ _ (j+1)]
      linarith only [h, ih (by omega)]
  rw [← he]
  exact optimal_hit _ _

def term (z : ℝ) (j : ℕ) : ℝ := renewal j * z / (2^(j+1) + z)

def J (z : ℝ) : ℝ := ∑' j, term z j

theorem term_range {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    0 ≤ term z j ∧ term z j ≤ z * (1/2:ℝ)^(j+1) := by
  have hp := renewal_range j
  unfold term
  constructor
  · exact div_nonneg (mul_nonneg hp.1 hz) (by positivity)
  · rw [div_pow, one_pow, ← mul_div_assoc, mul_one]
    exact div_le_div₀ hz (mul_le_of_le_one_left hz hp.2) (by positivity)
      (le_add_of_nonneg_right hz)

theorem term_summable {z : ℝ} (hz : 0 ≤ z) : Summable (term z) := by
  refine Summable.of_nonneg_of_le (fun j => (term_range hz j).1)
    (fun j => (term_range hz j).2) ?_
  simp_rw [pow_succ]
  exact ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right _).mul_left _

theorem J_bounds {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    (∑ j ∈ Finset.range n, term z j) ≤ J z ∧
    J z ≤ (∑ j ∈ Finset.range n, term z j) + z * (1/2:ℝ)^n := by
  have hs := term_summable hz
  constructor
  · exact hs.sum_le_tsum _ (fun j _ => (term_range hz j).1)
  · rw [J, ← hs.sum_add_tsum_nat_add n]
    apply add_le_add_right
    have hu : ∀ j : ℕ, term z (j+n) ≤ z * (1/2:ℝ)^(n+1) * (1/2:ℝ)^j := by
      intro j
      refine (term_range hz _).2.trans ?_
      rw [show j+n+1=n+1+j by omega, pow_add, mul_assoc]
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine le_trans (Summable.tsum_le_tsum hu ((summable_nat_add_iff n).mpr hs)
      (hg.mul_left _)) ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
    exact le_of_eq (by ring)

set_option maxHeartbeats 1500000 in
theorem critical_number : 0.425012030511 < J 1 ∧ J 1 < 0.425012030512 := by
  obtain ⟨hl,hu⟩ := J_bounds (show (0:ℝ) ≤ 1 by norm_num) 48
  constructor
  · refine lt_of_lt_of_le ?_ hl
    norm_num [Finset.sum_range_succ, term, renewal]
  · refine lt_of_le_of_lt hu ?_
    norm_num [Finset.sum_range_succ, term, renewal]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Likelihoods and fixed-cap expansions

The latent signed gaps are ±e² with total mass 1-e and conditional sign
mean a, and ±1/2 with total mass e and sign mean b. Word probabilities
are represented as densities with respect to the fair tree, so each new
bit is averaged with weights 1/2 and 1/2. All remainders for a fixed tree
are continuous in all three parameters. Compactness makes the estimates
uniform over the entire square of sign laws.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Topology Set

def target (e a b : ℝ) : ℝ := (1-e)*a + e*b

def factor (e a b : ℝ) (w : List Bool) : ℝ :=
  (1-e) * ((1+a)*word (e^2) w + (1-a)*word (-(e^2)) w)/2 +
    e * ((1+b)*word (1/2) w + (1-b)*word (-1/2) w)/2

def likelihood (e a b : ℝ) (T : Tape) : ℝ := (T.map (factor e a b)).prod

theorem word_split (d : ℝ) (w : List Bool) : word d (true::w) + word d (false::w) = 2 * word d w := by
  rw [word, word]
  ring

theorem factor_split (e a b : ℝ) (w : List Bool) :
    factor e a b (true::w) + factor e a b (false::w) = 2 * factor e a b w := by
  simp only [factor, word]
  ring

theorem likelihood_split (e a b : ℝ) (T : Tape) (i : ℕ) :
    (likelihood e a b (read T i true) + likelihood e a b (read T i false))/2 = likelihood e a b T := by
  have he : likelihood e a b (T[i]?.getD [] :: T.eraseIdx i) = likelihood e a b T := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h, Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map (factor e a b)).prod_eq
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.eraseIdx_of_length_le (by omega)]
      simp only [likelihood, List.map_cons, List.prod_cons, factor, word]
      ring
  refine Eq.trans ?_ he
  simp only [read, likelihood, List.map_cons, List.prod_cons, ← add_mul, factor_split]
  ring

theorem fair_likelihood (e a b : ℝ) (m r : ℕ) (p : Policy m r) (T : Tape) :
    fair m (likelihood e a b) r p T = likelihood e a b T := by
  induction r generalizing T with
  | zero => rfl
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    rw [fair, ih, ih, likelihood_split]

private theorem word_remainder (w : List Bool) (s : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ e, word (s*e^2) w = 1 + e^2 * R e := by
  induction w with
  | nil => exact ⟨fun _ => 0, continuous_const, by simp [word]⟩
  | cons b w ih =>
    obtain ⟨R,hR,he⟩ := ih
    cases b with
    | true =>
      refine ⟨fun e => R e + 2*s*(1+e^2*R e), by fun_prop, fun e => ?_⟩
      rw [word, he]
      ring
    | false =>
      refine ⟨fun e => R e - 2*s*(1+e^2*R e), by fun_prop, fun e => ?_⟩
      rw [word, he]
      ring

def offset (w : List Bool) : ℝ := (word (1/2) w + word (-1/2) w)/2 - 1

def H (T : Tape) : ℝ := (T.map offset).sum

private theorem factor_remainder (w : List Bool) :
    ∃ R : ℝ × ℝ × ℝ → ℝ, Continuous R ∧ ∀ e a b,
      factor e a b w = 1 + e * (offset w + b * diff w / 2) + e^2 * R (e,a,b) := by
  obtain ⟨P,hP,hp⟩ := word_remainder w 1
  obtain ⟨N,hN,hn⟩ := word_remainder w (-1)
  simp only [one_mul] at hp
  simp only [neg_one_mul] at hn
  refine ⟨fun x => (1-x.1) * ((1+x.2.1)*P x.1 + (1-x.2.1)*N x.1)/2, by fun_prop,
    fun e a b => ?_⟩
  rw [factor,hp,hn,offset,diff]
  ring

theorem likelihood_expansion (T : Tape) :
    ∃ R : ℝ × ℝ × ℝ → ℝ, Continuous R ∧ ∀ e a b,
      likelihood e a b T = 1 + e * (H T + b * D T / 2) + e^2 * R (e,a,b) := by
  induction T with
  | nil => exact ⟨fun _ => 0, continuous_const, by simp [likelihood, H, D]⟩
  | cons w T ih =>
    obtain ⟨R,hR,he⟩ := ih
    obtain ⟨P,hP,hp⟩ := factor_remainder w
    refine ⟨fun x => R x + P x +
      (offset w + x.2.2 * diff w / 2 + x.1 * P x) *
      (H T + x.2.2 * D T / 2 + x.1 * R x), by fun_prop, fun e a b => ?_⟩
    change factor e a b w * likelihood e a b T = _
    rw [hp, he]
    simp only [H,D,List.map_cons,List.sum_cons]
    ring

/-- Densities times the improvement over returning zero, on the signed scale. -/
def prize (e a b z : ℝ) (T : Tape) : ℝ :=
  likelihood e a b T * (2 * target e a b * z - z^2)

/-- A signed score and its reflection, mixed with equal probabilities. -/
def paired (e a b : ℝ) (T : Tape) : ℝ :=
  (prize e a b (e * D T / 2) T + prize e (-a) (-b) (e * D T / 2) T)/2

private theorem paired_expansion (T : Tape) :
    ∃ R : ℝ × ℝ × ℝ → ℝ, Continuous R ∧ ∀ e a b,
      paired e a b T = e^2 * (target e a b * b / 2 - 1/4) * D T ^ 2 + e^3 * R (e,a,b) := by
  obtain ⟨P,hP,hp⟩ := likelihood_expansion T
  refine ⟨fun x => target x.1 x.2.1 x.2.2 * D T * (P x - P (x.1,-x.2.1,-x.2.2))/2 -
    D T ^ 2 / 4 * (H T + x.1 * (P x + P (x.1,-x.2.1,-x.2.2))/2), ?_, fun e a b => ?_⟩
  · unfold target
    fun_prop
  · rw [paired,prize,prize,hp,hp,show target e (-a) (-b) = -target e a b by unfold target; ring]
    ring

theorem fair_expansion (m r : ℕ) (p : Policy m r) (T : Tape) :
    ∃ R : ℝ × ℝ × ℝ → ℝ, Continuous R ∧ ∀ e a b,
      fair m (paired e a b) r p T =
        e^2 * (target e a b * b / 2 - 1/4) * fair m (fun U => D U ^ 2) r p T + e^3 * R (e,a,b) := by
  induction r generalizing T with
  | zero => exact paired_expansion T
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨R,hR,hp⟩ := ih p (read T i true)
    obtain ⟨S,hS,hq⟩ := ih q (read T i false)
    refine ⟨fun x => (R x + S x)/2, by fun_prop, fun e a b => ?_⟩
    rw [fair,fair,hp,hq]
    ring

/-- The fair-prior gain at one terminal history, rescaled by e². -/
def bayes (e : ℝ) (T : Tape) : ℝ :=
  ((likelihood e 1 1 T - likelihood e (-1) (-1) T) / e)^2 /
    (2 * (likelihood e 1 1 T + likelihood e (-1) (-1) T))

theorem bayes_limit (T : Tape) :
    Tendsto (fun e => bayes e T) (𝓝[>] 0) (𝓝 (D T ^ 2 / 4)) ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < likelihood e 1 1 T + likelihood e (-1) (-1) T := by
  obtain ⟨P,hP,hp⟩ := likelihood_expansion T
  have hL (a b : ℝ) : Tendsto (fun e => likelihood e a b T) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun e : ℝ => 1 + e * (H T + b*D T/2) + e^2 * P (e,a,b)) := by
      fun_prop
    simp_rw [hp]
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hs := (hL 1 1).add (hL (-1) (-1))
  refine ⟨?_, hs.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1+1))⟩
  have hD : Tendsto (fun e => (likelihood e 1 1 T - likelihood e (-1) (-1) T) / e)
      (𝓝[>] 0) (𝓝 (D T)) := by
    have hc : Continuous (fun e : ℝ => D T + e * (P (e,1,1) - P (e,-1,-1))) := by fun_prop
    have ht : Tendsto (fun e : ℝ => D T + e * (P (e,1,1) - P (e,-1,-1))) (𝓝[>] 0)
        (𝓝 (D T)) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    rw [hp,hp,eq_div_iff he.ne']
    ring
  unfold bayes
  convert (hD.pow 2).div (hs.const_mul 2) (by norm_num) using 2
  norm_num

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Squared risk on arbitrary adaptive trees

A policy chooses the labels, and the independent binary tree of payments
specifies an arbitrary real output at every ordered terminal history. A
private seed can mix such rules. The lower bound is uniform over payments
by pointwise completion of the square and then over the finite set of
sampling trees. In this file the cap m is fixed as e tends to zero.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Topology Set MeasureTheory

def Pay : ℕ → Type
  | 0 => ℝ
  | r+1 => Pay r × Pay r

/-- Fair average of likelihood times squared error on the signed scale. -/
def risk (e a b : ℝ) (m : ℕ) : (r : ℕ) → Policy m r → Pay r → Tape → ℝ
  | 0, _, z, T => likelihood e a b T * ((show ℝ from z) - target e a b)^2
  | r+1, (i,p,q), (x,y), T =>
    (risk e a b m r p x (read T i true) + risk e a b m r q y (read T i false))/2

/-- Signed risks. Reflection complements every observed bit and negates
the output, equivalently negating both sign parameters. Averaging uses
one private fair bit. More general private seeds are allowed as well. -/
inductive Risks (m : ℕ) (e : ℝ) : (ℝ → ℝ → ℝ) → Prop
  | tree (p : Policy m m) (z : Pay m) : Risks m e (fun a b => risk e a b m m p z [])
  | reflect {f} : Risks m e f → Risks m e (fun a b => f (-a) (-b))
  | average {f g} : Risks m e f → Risks m e g → Risks m e (fun a b => (f a b + g a b)/2)
  | random {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ → ℝ → ℝ) (h : ∀ ω, Risks m e (f ω))
      (hi : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, Integrable (fun ω => f ω a b) μ) :
      Risks m e (fun a b => ∫ ω, f ω a b ∂μ)

/-- Improvements over the signed midpoint that can be guaranteed uniformly. -/
def improvements (m : ℕ) (e : ℝ) : Set ℝ :=
  {g | ∃ f, Risks m e f ∧ ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, g ≤ 1 - f a b}

def hardGain (m : ℕ) (e : ℝ) : ℝ := sSup (improvements m e)

private theorem complete_square {e u v z : ℝ} (he : 0 < e) (h : 0 < u+v) :
    (u+v)/2 - (u*(z-1)^2 + v*(z-(-1))^2)/2 ≤ e^2 * (((u-v)/e)^2 / (2*(u+v))) := by
  rw [div_pow, div_right_comm, mul_div_cancel₀ _ (pow_ne_zero 2 he.ne')]
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg ((u+v)*z - (u-v))]

/-- At the two all-equal sign laws. We retain the prefix mass in order to
sum the inequalities across the two children without further normalization. -/
theorem local_bayes (m r : ℕ) (p : Policy m r) (T : Tape) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ z : Pay r,
      (likelihood e 1 1 T + likelihood e (-1) (-1) T)/2 -
        (risk e 1 1 m r p z T + risk e (-1) (-1) m r p z T)/2 ≤
      e^2 * (fair m (fun U => D U ^ 2) r p T / 4 + δ) := by
  induction r generalizing T with
  | zero =>
    have ht := (bayes_limit T).1.eventually (gt_mem_nhds
      (show D T ^ 2 / 4 < D T ^ 2 / 4 + δ by linarith))
    filter_upwards [self_mem_nhdsWithin, (bayes_limit T).2, ht] with e (he : 0 < e) h₀ h z
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.le (sq_nonneg e))
    change (likelihood e 1 1 T + likelihood e (-1) (-1) T)/2 -
      (likelihood e 1 1 T * ((show ℝ from z)-target e 1 1)^2 +
       likelihood e (-1) (-1) T * ((show ℝ from z)-target e (-1) (-1))^2)/2 ≤ _
    rw [show target e 1 1 = 1 by unfold target; ring,
        show target e (-1) (-1) = -1 by unfold target; ring]
    exact complete_square he h₀
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    filter_upwards [ih p (read T i true), ih q (read T i false)] with e hp hq z
    obtain ⟨x,y⟩ := z
    rw [risk, risk, fair]
    linarith only [hp x, hq y, likelihood_split e 1 1 T i, likelihood_split e (-1) (-1) T i]

theorem Risks.prior {m : ℕ} {e B : ℝ} {f : ℝ → ℝ → ℝ} (h : Risks m e f)
    (ht : ∀ p : Policy m m, ∀ z : Pay m,
      1 - (risk e 1 1 m m p z [] + risk e (-1) (-1) m m p z [])/2 ≤ B) :
    1 - (f 1 1 + f (-1) (-1))/2 ≤ B := by
  induction h with
  | tree p z => exact ht p z
  | reflect _ ih =>
    simp only [neg_neg]
    linarith only [ih]
  | average _ _ ih₁ ih₂ => linarith only [ih₁,ih₂]
  | @random Ω _ μ _ f _ hi ih =>
    have ha := hi 1 (by norm_num) 1 (by norm_num)
    have hb := hi (-1) (by norm_num) (-1) (by norm_num)
    have he := integral_mono (μ := μ) (integrable_const (2*(1-B))) (ha.add hb)
      (show (fun _ : Ω => 2*(1-B)) ≤ (fun ω => f ω 1 1) + (fun ω => f ω (-1) (-1)) from
        fun ω => by simp only [Pi.add_apply]; linarith only [ih ω])
    simp only [Pi.add_apply] at he
    rw [integral_add ha hb, integral_const, probReal_univ, one_smul] at he
    linarith only [he]

theorem uniform_bayes (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ g ∈ improvements m e, g ≤ e^2 * (V m / 4 + δ) := by
  let _ := policies m m
  have hall := eventually_all.mpr (fun p : Policy m m => local_bayes m m p [] hd)
  filter_upwards [hall] with e he g hg
  obtain ⟨f,hf,hu⟩ := hg
  have ht : 1 - (f 1 1 + f (-1) (-1))/2 ≤ e^2 * (V m / 4 + δ) := by
    apply hf.prior
    intro p z
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_left (div_le_div_of_nonneg_right (fair_bound m m p) (by norm_num : (0:ℝ) ≤ 4)) δ)
      (sq_nonneg e))
    simpa [likelihood] using he p z
  linarith only [ht, hu 1 (by norm_num) 1 (by norm_num), hu (-1) (by norm_num) (-1) (by norm_num)]

private theorem paired_pay (m r : ℕ) (p : Policy m r) (T : Tape) (e : ℝ) :
    ∃ z : Pay r, ∀ a b,
      (risk e a b m r p z T + risk e (-a) (-b) m r p z T)/2 =
        (likelihood e a b T + likelihood e (-a) (-b) T)/2 * target e a b ^ 2 -
         fair m (paired e a b) r p T := by
  induction r generalizing T with
  | zero =>
    refine ⟨e * D T / 2, fun a b => ?_⟩
    change (likelihood e a b T * (e * D T / 2 - target e a b)^2 +
      likelihood e (-a) (-b) T * (e * D T / 2 - target e (-a) (-b))^2)/2 =
      _ - paired e a b T
    rw [paired,prize,prize,show target e (-a) (-b) = -target e a b by unfold target; ring]
    ring
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨x,hx⟩ := ih p (read T i true)
    obtain ⟨y,hy⟩ := ih q (read T i false)
    refine ⟨(x,y), fun a b => ?_⟩
    rw [risk,risk,fair]
    linarith only [hx a b, hy a b,
      congrArg (fun u => u * target e a b ^ 2) (likelihood_split e a b T i),
      congrArg (fun u => u * target e a b ^ 2) (likelihood_split e (-a) (-b) T i)]

theorem paired_risk (m : ℕ) (p : Policy m m) (e : ℝ) :
    Risks m e (fun a b => target e a b ^ 2 - fair m (paired e a b) m p []) := by
  obtain ⟨z,hz⟩ := paired_pay m m p [] e
  have h := (Risks.tree (e := e) p z).average (Risks.tree (e := e) p z).reflect
  convert h using 1
  funext a b
  rw [hz]
  simp [likelihood]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Fixed hard caps

For every fixed integer cap m, the gain over the midpoint on the signed
scale divided by e² tends to V m / 4. Both the explicit construction and
the upper bound use the same statistical tree model in `SparseRisk`.
The argument uses finiteness of the policy space at fixed m and asserts
no uniform rate when m varies with e.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Topology Set

private theorem target_bound {e u a b : ℝ} (he : e ≤ 1) (hu : u ≤ e)
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    (target e a b - u*b)^2 ≤ (1-u)^2 := by
  have ha' : |a| ≤ 1 := abs_le.mpr ha
  have hb' : |b| ≤ 1 := abs_le.mpr hb
  rw [show target e a b - u*b = (1-e)*a + (e-u)*b by unfold target; ring]
  apply sq_le_sq.mpr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr he),
    abs_of_nonneg (sub_nonneg.mpr hu), abs_of_nonneg (sub_nonneg.mpr (hu.trans he))]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr he) ha',
    mul_le_of_le_one_right (sub_nonneg.mpr hu) hb']

/-- The fair-optimal policy with signed score eD/2, randomly reflected.
The remainder is bounded independently of both sign parameters. -/
theorem achievable (m : ℕ) :
    ∃ C : ℝ, ∀ e ∈ Icc (0:ℝ) 1, e * (V m / 4) ≤ 1 →
      e^2 * (V m / 4 - e^2 * (V m / 4)^2 - e*C) ∈ improvements m e := by
  obtain ⟨p,hp⟩ := (optimal_fair_policy m).1
  obtain ⟨R,hR,heq⟩ := fair_expansion m m p []
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨C, fun e he hu => ⟨_, paired_risk m p e, ?_⟩⟩
  intro a ha b hb
  have h₀ : e^2 * (V m / 4) ≤ e := by
    linarith only [mul_le_mul_of_nonneg_left hu he.1]
  have h₁ := target_bound he.2 h₀ ha hb
  have h₂ := hC (e,a,b) ⟨he,ha,hb⟩
  rw [Real.norm_eq_abs] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp h₂).1 (pow_nonneg he.1 3)
  dsimp only at hp
  rw [heq, hp]
  linarith only [h₁, h₃, sq_nonneg (e^2 * (V m / 4) * b)]

theorem hardGain_bounds (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), V m / 4 - δ ≤ hardGain m e / e^2 ∧
      hardGain m e / e^2 ≤ V m / 4 + δ := by
  obtain ⟨C,hC⟩ := achievable m
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hu : ∀ᶠ e in 𝓝[>] (0:ℝ), e * (V m/4) < 1 :=
    (he.mul_const _).eventually (gt_mem_nhds (by simp))
  have hr : ∀ᶠ e in 𝓝[>] (0:ℝ), e^2 * (V m / 4)^2 + e*C < δ :=
    (((he.pow 2).mul_const _).add (he.mul_const C)).eventually
      (gt_mem_nhds (by simpa using hd))
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds zero_lt_one),
    hu, hr, uniform_bayes m hd] with e (he₀ : 0 < e) he₁ hu' hr' hb
  have hm := hC e ⟨he₀.le,he₁.le⟩ hu'.le
  have hbound : BddAbove (improvements m e) := ⟨_, hb⟩
  have hlo : e^2 * (V m / 4 - e^2 * (V m / 4)^2 - e*C) ≤ hardGain m e :=
    le_csSup hbound hm
  have hhi : hardGain m e ≤ e^2 * (V m / 4 + δ) := csSup_le ⟨_, hm⟩ hb
  constructor
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hr']) (sq_nonneg e)).trans hlo
  · rw [div_le_iff₀ (by positivity), mul_comm]
    exact hhi

/-- The exact fixed-cap part of Theorem 1 of the sparse note. -/
theorem fixed_cap (m : ℕ) :
    Tendsto (fun e => hardGain m e / e^2) (𝓝[>] (0:ℝ)) (𝓝 (V m / 4)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    filter_upwards [hardGain_bounds m (show 0 < (V m / 4 - l) / 2 by linarith)] with e h
    linarith only [hl,h.1]
  · intro u hu
    filter_upwards [hardGain_bounds m (show 0 < (u - V m / 4) / 2 by linarith)] with e h
    linarith only [hu,h.2]

theorem fixed_twelve :
    Tendsto (fun e => hardGain 12 e / e^2) (𝓝[>] (0:ℝ)) (𝓝 (2516241 / 1024)) := by
  rw [← twelve]
  exact fixed_cap 12

end ThresholdHC.SharpConstants.Sparse
end
