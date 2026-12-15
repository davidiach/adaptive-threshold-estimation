import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ThresholdHC.SharpConstants.SparseShort
import ThresholdHC.SharpConstants.SparseWindow

/-!
# Rare deterministic coins. Uniform critical error scale
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Topology

theorem critical_scale {ι : Type*} {l : Filter ι} {m k : ι → ℕ} {e : ι → ℝ} {M : ℝ}
    (hm : Tendsto m l atTop) (hk : ∀ᶠ i in l, 2*(k i+1) ≤ m i+1)
    (he : ∀ᶠ i in l, 0 < e i) (hM : ∀ᶠ i in l, e i * 2^m i ≤ M) :
    Tendsto (fun i => e i * (m i:ℝ)^2 * 2^(k i+1)) l (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hm
  have hu := ht.const_mul (2*M^2)
  rw [mul_zero] at hu
  have hs : Tendsto (fun i => (e i * (m i:ℝ)^2 * 2^(k i+1))^2) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall (fun _ => sq_nonneg _)) ?_
    filter_upwards [hk,he,hM] with i hi hi' hi''
    have hp : ((2:ℝ)^(k i+1))^2 ≤ 2^m i * 2 := by
      rw [← pow_mul,Nat.mul_comm,← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) hi
    have hh := pow_le_pow_left₀ (show 0 ≤ e i * 2^m i by positivity) hi'' 2
    change _ ≤ 2*M^2*((m i:ℝ)^4*(1/2:ℝ)^m i)
    calc
      _ ≤ (e i * (m i:ℝ)^2)^2 * (2^m i * 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      _ = 2*(e i * 2^m i)^2*((m i:ℝ)^4*(1/2:ℝ)^m i) := by
        rw [div_pow,one_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num))
        (by positivity)
  have h := hs.sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [he] with i hi
  exact Real.sqrt_sq (by positivity)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Critical-window likelihood lower bound

Pad to the label budget with empty words and retain the contributions of
no rare coin and of exactly one rare coin. The constant and linear terms
in the rare sign have simple averages on every fair policy tree.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

def criticalMass (e : ℝ) (m : ℕ) (T : Tape) := 1 + e * (m + H T)
def criticalSignal (e : ℝ) (T : Tape) := e * D T / 2
def criticalFloor (e : ℝ) (m : ℕ) := (1-2*e^2)^m * (1-e)^m

variable {e a b : ℝ} {m : ℕ} {T : Tape}

private theorem floor_bit (he : e ∈ Icc (0:ℝ) (1/2)) : 0 ≤ 1 - 2*e^2 := by
  nlinarith [he.1, he.2]

theorem criticalFloor_nonneg (he : e ∈ Icc (0:ℝ) (1/2)) (m : ℕ) :
    0 ≤ criticalFloor e m :=
  mul_nonneg (pow_nonneg (floor_bit he) _) (pow_nonneg (by linarith [he.2]) _)

private theorem critical_rare (hb : b ∈ Icc (-1:ℝ) 1) (w : List Bool) :
    0 ≤ 1 + offset w + b * diff w / 2 := by
  have hw (d : ℝ) (hd : |d| ≤ 1/2) : 0 ≤ word d w := by
    obtain ⟨hl,hu⟩ := abs_le.mp hd
    induction w with
    | nil => simp [word]
    | cons c w ih =>
      cases c <;> rw [word] <;> exact mul_nonneg (by linarith) ih
  unfold offset diff
  linarith only [mul_nonneg (show 0 ≤ 1+b by linarith [hb.1]) (hw (1/2) (by norm_num)),
    mul_nonneg (show 0 ≤ 1-b by linarith [hb.2]) (hw (-1/2) (by norm_num))]

private theorem critical_linear (he : 0 ≤ e) (hb : b ∈ Icc (-1:ℝ) 1) (ht : T.length ≤ m) :
    1 ≤ criticalMass e m T + b * criticalSignal e T := by
  have hh : 0 ≤ (T.length:ℝ) + H T + b * D T / 2 := by
    clear ht
    induction T with
    | nil => simp [H, D]
    | cons w T ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, H, D, List.map_cons,
        List.sum_cons] at ih ⊢
      linarith only [ih, critical_rare hb w]
  have htm : (T.length:ℝ) ≤ m := by exact_mod_cast ht
  unfold criticalMass criticalSignal
  linarith only [mul_nonneg he hh, mul_le_mul_of_nonneg_left htm he]

theorem critical_signal_le (he : 0 ≤ e) (ht : T.length ≤ m) :
    1 + |criticalSignal e T| ≤ criticalMass e m T := by
  rw [← le_sub_iff_add_le', abs_le]
  constructor <;> linarith only [critical_linear (b := 1) he (by constructor <;> norm_num) ht,
    critical_linear (b := -1) he (by constructor <;> norm_num) ht]

private theorem critical_read_sum (f : List Bool → ℝ) (h0 : f [] = 0)
    (hs : ∀ w, f (true::w) + f (false::w) = 2 * f w) (T : Tape) (i : ℕ) :
    ((read T i true).map f).sum + ((read T i false).map f).sum = 2 * (T.map f).sum := by
  have hr : ((T[i]?.getD [] :: T.eraseIdx i).map f).sum = (T.map f).sum := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h, Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map f).sum_eq
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.eraseIdx_of_length_le (by omega)]
      simp [h0]
  simp only [read, List.map_cons, List.sum_cons] at hr ⊢
  linarith only [hr, hs (T[i]?.getD [])]

theorem criticalMass_split (e : ℝ) (m : ℕ) (T : Tape) (i : ℕ) :
    (criticalMass e m (read T i true) + criticalMass e m (read T i false))/2 =
      criticalMass e m T := by
  have h := critical_read_sum offset (by norm_num [offset,word])
    (by intro w; simp only [offset,word]; ring) T i
  unfold criticalMass H
  linarith only [congrArg (fun x => e*x) h]

theorem criticalSignal_split (e : ℝ) (T : Tape) (i : ℕ) :
    (criticalSignal e (read T i true) + criticalSignal e (read T i false))/2 =
      criticalSignal e T := by
  have h := critical_read_sum diff (by norm_num [diff,word])
    (by intro w; simp only [diff,word]; ring) T i
  unfold criticalSignal D
  linarith only [congrArg (fun x => e*x) h]

theorem fair_criticalMass (e : ℝ) (m r : ℕ) (p : Policy m r) (T : Tape) :
    fair m (criticalMass e m) r p T = criticalMass e m T := by
  induction r generalizing T with
  | zero => rfl
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    rw [fair, ih, ih, criticalMass_split]

theorem fair_criticalSignal (e : ℝ) (m r : ℕ) (p : Policy m r) (T : Tape) :
    fair m (criticalSignal e) r p T = criticalSignal e T := by
  induction r generalizing T with
  | zero => rfl
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    rw [fair, ih, ih, criticalSignal_split]

private theorem critical_word (he : e ∈ Icc (0:ℝ) (1/2)) {d : ℝ} (hd : |d| ≤ e^2)
    (w : List Bool) : (1-2*e^2)^w.length ≤ word d w := by
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  have hp := floor_bit he
  induction w with
  | nil => simp [word]
  | cons c w ih =>
    cases c <;> rw [List.length_cons, pow_succ', word] <;>
      exact mul_le_mul (by linarith) ih (pow_nonneg hp _) (by linarith)

private theorem critical_factor (he : e ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Icc (-1:ℝ) 1)
    (hb : b ∈ Icc (-1:ℝ) 1) (w : List Bool) :
    (1-2*e^2)^w.length * (1-e) * (1 + e*(1 + offset w + b*diff w/2)) ≤
      factor e a b w := by
  have he' : 0 ≤ 1-e := by linarith [he.2]
  have hw₁ := critical_word he (d := e^2) (by simp) w
  have hw₂ := critical_word he (d := -(e^2)) (by simp) w
  have h₁ := mul_le_mul_of_nonneg_left hw₁
    (mul_nonneg he' (show 0 ≤ 1+a by linarith [ha.1]))
  have h₂ := mul_le_mul_of_nonneg_left hw₂
    (mul_nonneg he' (show 0 ≤ 1-a by linarith [ha.2]))
  have ht := mul_le_of_le_one_left (mul_nonneg he.1 (critical_rare hb w))
    ((mul_le_of_le_one_left he' (pow_le_one₀ (floor_bit he) (by nlinarith) (n := w.length))).trans
      (show 1-e ≤ 1 by linarith [he.1]))
  unfold factor
  unfold offset diff at ht ⊢
  linarith only [h₁, h₂, ht]

/-- Retain the degree-zero and degree-one terms of the nonnegative product
over the padded labels. The bit discount still reflects the actual tape. -/
private theorem critical_padded (he : e ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Icc (-1:ℝ) 1)
    (hb : b ∈ Icc (-1:ℝ) 1) (ht : T.length ≤ m) :
    (1-2*e^2)^(flips T) * (1-e)^m * (criticalMass e m T + b*criticalSignal e T) ≤
      likelihood e a b T := by
  have he' : 0 ≤ 1-e := by linarith [he.2]
  induction m generalizing T with
  | zero =>
    have : T = [] := by simpa using ht
    simp [this, flips, criticalMass, criticalSignal, likelihood, H, D]
  | succ m ih =>
    have step (w : List Bool) (U : Tape) (hu : U.length ≤ m) :
        (1-2*e^2)^(flips (w::U)) * (1-e)^(m+1) *
          (criticalMass e (m+1) (w::U) + b*criticalSignal e (w::U)) ≤
        likelihood e a b (w::U) := by
      let x := e*(1 + offset w + b*diff w/2)
      let y := criticalMass e m U + b*criticalSignal e U
      let p := (1-2*e^2)^w.length * (1-e)
      let q := (1-2*e^2)^(flips U) * (1-e)^m
      have hx : 0 ≤ x := mul_nonneg he.1 (critical_rare hb w)
      have hy : 1 ≤ y := critical_linear he.1 hb hu
      have hp : 0 ≤ p := mul_nonneg (pow_nonneg (floor_bit he) _) he'
      have hq : 0 ≤ q := mul_nonneg (pow_nonneg (floor_bit he) _) (pow_nonneg he' _)
      have hm : criticalMass e (m+1) (w::U) + b*criticalSignal e (w::U) = y + x := by
        simp only [x,y,criticalMass,criticalSignal,H,D,List.map_cons,List.sum_cons,
          Nat.cast_add,Nat.cast_one]
        ring
      have hf : (1-2*e^2)^(flips (w::U)) * (1-e)^(m+1) = p*q := by
        rw [show flips (w::U) = w.length + flips U from rfl, pow_add, pow_succ']
        unfold p q
        ring
      have hl : p * (1+x) ≤ factor e a b w := critical_factor he ha hb w
      rw [hm, hf]
      calc
        p*q*(y+x) ≤ p*q*((1+x)*y) := mul_le_mul_of_nonneg_left
          (by linarith only [mul_le_mul_of_nonneg_left hy hx]) (mul_nonneg hp hq)
        _ = (p*(1+x))*(q*y) := by ring
        _ ≤ factor e a b w * likelihood e a b U := mul_le_mul hl (ih hu)
          (mul_nonneg hq (by linarith only [hy]))
          ((mul_nonneg hp (by linarith only [hx])).trans hl)
    cases T with
    | nil =>
      have h := step [] [] (by simp)
      norm_num [criticalMass,criticalSignal,H,D,offset,diff,word,likelihood,factor,flips] at h ⊢
      linarith only [h]
    | cons w T => exact step w T (by simpa using ht)

theorem critical_dominance (he : e ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Icc (-1:ℝ) 1)
    (hb : b ∈ Icc (-1:ℝ) 1) (ht : T.length ≤ m) (hf : flips T ≤ m) :
    criticalFloor e m * (criticalMass e m T + b*criticalSignal e T) ≤ likelihood e a b T := by
  apply le_trans _ (critical_padded he ha hb ht)
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (critical_linear he.1 hb ht))
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (floor_bit he) (by nlinarith) hf) (pow_nonneg (by linarith [he.2]) m)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Long-run reward on actual adaptive tapes
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Finset

/-- Fair-reference diagonal contribution from long labels. Only one can be
present when the entire cap is less than twice the cutoff. -/
def criticalPayoff (e : ℝ) (k : ℕ) (T : Tape) :=
  (T.map (fun w => if k+2 ≤ w.length then
    runPrize e ((word (1/2) w + word (-1/2) w)/2) else 0)).sum

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Uniform approximation by the unique long label

There is at most one label of length at least k+2. Its contribution to
the absolute signal and to the nonconstant part of the mass is identical.
All other labels, including the empty ones, have total mass at most
e m 2^(k+1). The resulting deterministic error retains a factor of the
nonconstant mass, which has small fair expectation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private theorem extreme_word (d : ℝ) (hd : |d| = 1/2) (w : List Bool) :
    0 ≤ word d w ∧ word d w ≤ 2^w.length := by
  constructor
  · have hh := abs_le.mp hd.le
    induction w with
    | nil => simp [word]
    | cons b w ih =>
      cases b <;> rw [word] <;> exact mul_nonneg (by linarith [hh.1,hh.2]) ih
  · have h := word_deviation w (d:=d) (by rw [hd]; norm_num)
    rw [hd] at h
    linarith only [(abs_le.mp h).2]

private theorem label_bounds (w : List Bool) :
    |diff w / 2| ≤ offset w + 1 ∧ offset w + 1 ≤ 2^w.length := by
  obtain ⟨hp,hp'⟩ := extreme_word (1/2) (by norm_num) w
  obtain ⟨hn,hn'⟩ := extreme_word (-1/2) (by norm_num) w
  unfold diff offset
  rw [abs_le]
  constructor
  · constructor <;> linarith only [hp,hn]
  · linarith only [hp',hn']

private theorem live_weight (w : List Bool) (hw : 0 < w.length) :
    |diff w / 2| = (word (1/2) w + word (-1/2) w)/2 := by
  cases w with
  | nil => simp at hw
  | cons b w =>
    have hp := (extreme_word (1/2) (by norm_num) w).1
    have hn := (extreme_word (-1/2) (by norm_num) w).1
    cases b
    · have h : word (1/2) (false::w) = 0 := by norm_num [word]
      have h' := (extreme_word (-1/2) (by norm_num) (false::w)).1
      unfold diff
      rw [h,abs_of_nonpos (by linarith)]
      ring
    · have h : word (-1/2) (true::w) = 0 := by norm_num [word]
      have h' := (extreme_word (1/2) (by norm_num) (true::w)).1
      unfold diff
      rw [h,abs_of_nonneg (by linarith)]
      ring

private theorem short_mass (e : ℝ) (k : ℕ) (T : Tape) (ht : ∀ w ∈ T, w.length ≤ k+1) :
    |D T / 2| ≤ (T.length:ℝ) + H T ∧
    (T.length:ℝ) + H T ≤ T.length * (2:ℝ)^(k+1) ∧ criticalPayoff e k T = 0 := by
  induction T with
  | nil => simp [D,H,criticalPayoff]
  | cons w T ih =>
    rw [List.forall_mem_cons] at ht
    obtain ⟨hd,hh,hp⟩ := ih ht.2
    have hu := label_bounds w
    have hw := (hu.2.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht.1))
    rw [show D (w::T) = diff w + D T by rfl,show H (w::T) = offset w + H T by rfl,
      List.length_cons,Nat.cast_succ,add_div]
    refine ⟨(abs_add_le ..).trans ?_,?_,?_⟩
    · linarith only [hd,hu.1]
    · linarith only [hw,hh]
    · simp [criticalPayoff,show ¬k+2 ≤ w.length by omega] at hp ⊢
      exact hp

private theorem word_le_flips {w : List Bool} {T : Tape} (h : w ∈ T) : w.length ≤ flips T := by
  induction T with
  | nil => simp at h
  | cons u T ih =>
    rw [show flips (u::T) = u.length + flips T by rfl]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (by omega)

private theorem separate_label (e : ℝ) (k : ℕ) (T : Tape) (hf : flips T < 2*(k+2)) :
    ∃ z : ℝ, 0 ≤ z ∧ criticalPayoff e k T = runPrize e z ∧
      |D T / 2| ≤ (T.length:ℝ) + H T ∧
      |(|D T / 2|) - z| ≤ (T.length:ℝ) + H T - z ∧
      (T.length:ℝ) + H T - z ≤ T.length * (2:ℝ)^(k+1) := by
  by_cases hs : ∀ w ∈ T, w.length ≤ k+1
  · obtain ⟨hd,hh,hp⟩ := short_mass e k T hs
    refine ⟨0,le_rfl,?_,hd,?_,?_⟩
    · simp [hp,runPrize]
    · simpa using hd
    · simpa using hh
  push Not at hs
  obtain ⟨w,hw,hl⟩ := hs
  obtain ⟨A,B,rfl⟩ := List.mem_iff_append.mp hw
  have heq : flips (A ++ w::B) = w.length + flips (A++B) := by
    simp [flips]; omega
  have hs : ∀ u ∈ A++B, u.length ≤ k+1 := by
    intro u hu
    have hh := word_le_flips hu
    omega
  obtain ⟨hd,hh,hp⟩ := short_mass e k (A++B) hs
  have hp' : criticalPayoff e k (A ++ w::B) =
      runPrize e ((word (1/2) w + word (-1/2) w)/2) := by
    simp only [criticalPayoff,List.map_append,List.map_cons,List.sum_append,List.sum_cons,
      ite_eq_left (show k+2 ≤ w.length by omega)] at hp ⊢
    linarith only [hp]
  have hD : D (A ++ w::B) / 2 = diff w/2 + D (A++B)/2 := by
    simp only [D,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    ring
  have hH : ((A ++ w::B).length:ℝ) + H (A ++ w::B) =
      (word (1/2) w + word (-1/2) w)/2 + ((A++B).length + H (A++B)) := by
    simp only [H,List.map_append,List.map_cons,List.sum_append,List.sum_cons,List.length_append,
      List.length_cons,Nat.cast_add,Nat.cast_succ,offset]
    ring
  have hw' := live_weight w (by omega)
  refine ⟨_,hw' ▸ abs_nonneg _,hp',?_,?_,?_⟩
  · rw [hD,hH,← hw']
    exact (abs_add_le ..).trans (add_le_add_right hd _)
  · rw [hD,hH,← hw',add_sub_cancel_left]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using hd)
  · rw [hH,add_sub_cancel_left]
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show (A++B).length ≤ (A ++ w::B).length by simp)) (by positivity)


private theorem quotient_approx {e u v d r : ℝ} (he : e ≤ 1/2) (hr : e ≤ r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d) (hd' : d ≤ u)
    (hdv : |d-v| ≤ u-v) (huv : u-v ≤ r) (he₀ : 0 < e) :
    |d^2/(1+u) - v^2/(1-e+v)| ≤ 4*r*u := by
  have h₀ : v ≤ u := by linarith only [hdv,abs_nonneg (d-v)]
  have h₁ : 0 < 1-e+v := by linarith
  have h₂ : 0 ≤ r := he₀.le.trans hr
  apply (abs_sub_le _ (v^2/(1+u)) _).trans
  have h₃ : |d^2/(1+u) - v^2/(1+u)| ≤ 2*r*u := by
    rw [← sub_div, sq_sub_sq, abs_div, abs_of_pos (show 0 < 1+u by positivity),abs_mul,
      abs_of_nonneg (add_nonneg hd hv)]
    refine (div_le_self (by positivity) (by linarith)).trans ?_
    have h := mul_le_mul (show d+v ≤ 2*u by linarith) (hdv.trans huv)
      (abs_nonneg _) (by positivity)
    linarith only [h]
  have h₄ : |v^2/(1+u) - v^2/(1-e+v)| ≤ 2*r*u := by
    rw [abs_sub_comm, show v^2/(1-e+v) - v^2/(1+u) =
      (v/(1-e+v))*(v/(1+u))*(u-v+e) by field_simp; ring]
    have h : 0 ≤ u-v+e := by linarith
    rw [abs_of_nonneg (by positivity)]
    have h' : v/(1-e+v) ≤ 1 := (div_le_one h₁).mpr (by linarith)
    have h'' : v/(1+u) ≤ u := (div_le_self hv (by linarith)).trans h₀
    have hh := mul_le_mul (mul_le_mul h' h'' (by positivity) zero_le_one)
      (show u-v+e ≤ 2*r by linarith) h (by positivity)
    linarith only [hh]
  linarith only [h₃,h₄]

/-- At each terminal history, the single long label captures the quadratic
signal up to an error proportional to the excess mass of the history. -/
theorem critical_approx {e : ℝ} {m k : ℕ} {T : Tape} (he : 0 < e) (he' : e ≤ 1/2)
    (hm : 1 ≤ m) (hk : m < 2*(k+2)) (hf : flips T ≤ m) (ht : T.length ≤ m) :
    |criticalSignal e T ^ 2 / criticalMass e m T - criticalPayoff e k T| ≤
      4 * (e * (m:ℝ) * 2^(k+1)) * (criticalMass e m T - 1) := by
  obtain ⟨z,hz,hp,hd,hdv,huv⟩ := separate_label e k T (hf.trans_lt hk)
  have ht' : (T.length:ℝ) ≤ m := by exact_mod_cast ht
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₀ : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
  have h₁ : |D T / 2| ≤ (m:ℝ) + H T := by linarith
  have h₂ : e ≤ e*m*2^(k+1) :=
    (le_mul_of_one_le_right he.le hm').trans (le_mul_of_one_le_right (by positivity) h₀)
  have h₃ : |e*|D T / 2| - e*z| ≤ e*(m + H T)-e*z := by
    rw [← mul_sub,abs_mul,abs_of_pos he]
    linarith only [mul_le_mul_of_nonneg_left hdv he.le, mul_le_mul_of_nonneg_left ht' he.le]
  have h₄ : e*(m + H T)-e*z ≤ e*m*2^(k+1) := by
    have h : m + H T - z ≤ m*(2:ℝ)^(k+1) := by
      linarith only [huv,mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht')]
    linarith only [mul_le_mul_of_nonneg_left h he.le]
  have h₅ : 0 ≤ (m:ℝ) + H T := (abs_nonneg _).trans h₁
  rw [hp,runPrize,criticalSignal,criticalMass,add_sub_cancel_left,
    show (e*D T/2)^2 = (e*|D T/2|)^2 by rw [mul_pow,sq_abs]; ring]
  exact quotient_approx he' h₂ (by positivity) (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left h₁ he.le) h₃ h₄ he

end ThresholdHC.SharpConstants.Sparse
end
