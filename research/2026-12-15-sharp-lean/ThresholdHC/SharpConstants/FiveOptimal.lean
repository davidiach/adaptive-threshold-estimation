import ThresholdHC.SharpConstants.FiveRootAPI

/-!
# An exact five-flip sampling tree at a continuum of parameters

The interval oracle uses only natural numbers. At every reachable
decision the proposed continuation has a certifiable strict advantage
over all other actions, even when those actions are followed by optimal
continuations. The real-valued theorem below supplies its interpretation.
-/
namespace ThresholdHC.SharpConstants.Five.Fixed
open Sparse (Policy Tape read)
abbrev Band := ℕ × ℕ × ℕ × ℕ × ℕ
namespace Band

def M : ℕ := 10^15

def knownBox : Band := (12045975798853,12045975798855,M,M,0)
def commonBox : Band := (548042870300842,548042870300845,25806151755042,25806151755046,M)

def factor (s : Band) (hi b : Bool) (w : List Bool) : ℕ :=
  M - (if hi then s.1 else s.2.1) +
  (if hi then s.2.1 else s.1) * (if w.all (· == b) then 2^w.length else 0)

def numerator (s : Band) (hi b : Bool) (T : Tape) :=
  s.2.2.2.2*M^T.length + (if hi then s.2.2.2.1 else s.2.2.1)*(T.map (factor s hi b)).prod

def amount (s : Band) (hi : Bool) (T : Tape) :=
  let u := numerator s hi true T
  let v := numerator s hi false T
  u*v/(2*(u+v)*M^T.length)

def low (s : Band) : ℕ → Tape → ℕ
  | 0,T => amount s false T
  | r+1,T => lowerMin (fun i =>
      (low s r (read T i true) + low s r (read T i false))/2) T.length

def high (s : Band) : (r : ℕ) → Policy 5 r → Tape → ℕ
  | 0,_,T => amount s true T + 1
  | r+1,(i,p,q),T =>
      (high s r p (read T i true) + high s r q (read T i false))/2 + 1

def check (s : Band) : (r : ℕ) → Policy 5 r → Tape → Bool
  | 0,_,_ => true
  | r+1,(i,p,q),T =>
    check s r p (read T i true) && check s r q (read T i false) &&
      (List.range (T.length+1)).all fun j =>
        j == min i.val T.length ||
        high s (r+1) (i,p,q) T * 2 ≤ low s r (read T j true) + low s r (read T j false)

set_option maxHeartbeats 6000000 in
theorem check_known : check knownBox 5 (plan large).1 [] = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem check_common : check commonBox 5 (plan large).1 [] = true := by
  decide +kernel

end Band
end ThresholdHC.SharpConstants.Five.Fixed

noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Sparse (Policy Tape read word)
namespace Band

structure Contains (s : Band) (t b f : ℝ) : Prop where
  tl : s.1 ≤ t*(M:ℝ)
  th : t*(M:ℝ) ≤ s.2.1
  bl : s.2.2.1 ≤ b*(M:ℝ)
  bh : b*(M:ℝ) ≤ s.2.2.2.1
  fair : f*(M:ℝ) = s.2.2.2.2
  positive : 0 < s.2.2.1
  below : s.2.1 < M

def density (t b f δ : ℝ) (i : Bool) (T : Tape) :=
  f*likelihood 0 δ i T + b*likelihood t δ i T

def ψ (x y : ℝ) := x*y/(2*(x+y))

def endCost (t b f δ : ℝ) (T : Tape) :=
  ψ (density t b f δ true T) (density t b f δ false T)

private theorem word_zero (w : List Bool) : word 0 w = 1 := by
  induction w with
  | nil => rfl
  | cons i w ih => cases i <;> simp [word,ih]

private theorem word_one (w : List Bool) (i : Bool) :
    word (if i then 1/2 else -1/2) w = if w.all (· == i) then 2^w.length else 0 := by
  induction w with
  | nil => simp [word]
  | cons k w ih =>
    cases k <;> simp only [word,ih,List.all_cons,List.length_cons,pow_succ] <;> cases i <;>
      norm_num <;> split_ifs <;> ring

private theorem fair_density (i : Bool) (T : Tape) : likelihood 0 0 i T = 1 := by
  induction T with
  | nil => rfl
  | cons w T ih => simp [likelihood,word_zero] at ih ⊢

variable {s : Band} {t b f : ℝ}

private theorem factor_bounds (h : Contains s t b f) (w : List Bool) (i : Bool) :
    let x := (1-t)*word (if i then 0 else -0) w + t*word (if i then 1/2 else -1/2) w
    (factor s false i w:ℝ) ≤ x*(M:ℝ) ∧ x*(M:ℝ) ≤ factor s true i w := by
  intro x
  have hh : s.1 ≤ M := Nat.le_trans (by exact_mod_cast h.tl.trans h.th) h.below.le
  let k := if w.all (· == i) then (2:ℕ)^w.length else 0
  have he : x*(M:ℝ) = M - t*(M:ℝ) + t*(M:ℝ)*(k:ℝ) := by
    unfold x k
    simp only [word_one,neg_zero,ite_self,word_zero]
    split_ifs <;> push_cast <;> ring
  rw [he]
  simp only [factor, Bool.false_eq_true, ite_false, ite_true, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub h.below.le, Nat.cast_sub hh]
  exact ⟨add_le_add (sub_le_sub_left h.th _) (mul_le_mul_of_nonneg_right h.tl (Nat.cast_nonneg k)),
    add_le_add (sub_le_sub_left h.tl _) (mul_le_mul_of_nonneg_right h.th (Nat.cast_nonneg k))⟩

private theorem product_bounds (h : Contains s t b f) (T : Tape) (i : Bool) :
    ((T.map (factor s false i)).prod:ℝ) ≤ likelihood t 0 i T*(M:ℝ)^T.length ∧
    likelihood t 0 i T*(M:ℝ)^T.length ≤ (T.map (factor s true i)).prod := by
  induction T with
  | nil => simp [likelihood]
  | cons w T ih =>
    have hw := factor_bounds h w i
    dsimp only at hw
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_mul,pow_succ]
    rw [show likelihood t 0 i (w::T) =
        ((1-t)*word (if i then 0 else -0) w + t*word (if i then 1/2 else -1/2) w) *
          likelihood t 0 i T from rfl]
    constructor
    · convert mul_le_mul hw.1 ih.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hw.1) using 1
      ring
    · convert mul_le_mul hw.2 ih.2 ((Nat.cast_nonneg _).trans ih.1) (Nat.cast_nonneg _) using 1
      ring

private theorem numerator_bounds (h : Contains s t b f) (T : Tape) (i : Bool) :
    let y := (M:ℝ)^(T.length)*((M:ℝ)*density t b f 0 i T)
    0 < (numerator s false i T:ℝ) ∧ (numerator s false i T:ℝ) ≤ y ∧
    y ≤ numerator s true i T := by
  intro y
  have hv : y = (s.2.2.2.2:ℝ)*M^T.length + (b*(M:ℝ))*(likelihood t 0 i T*(M:ℝ)^T.length) := by
    unfold y density
    rw [fair_density,← h.fair]
    ring
  rw [hv]
  have hx := product_bounds h T i
  have hp : ∀ T : Tape, 0 < (T.map (factor s false i)).prod := by
    intro W
    induction W with
    | nil => simp
    | cons w W ih =>
      exact Nat.mul_pos (Nat.add_pos_left (Nat.sub_pos_of_lt h.below) _) ih
  simp only [numerator, Bool.false_eq_true, ite_false, ite_true,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  exact ⟨add_pos_of_nonneg_of_pos (by positivity)
    (mul_pos (by exact_mod_cast h.positive) (by exact_mod_cast hp T)),
    add_le_add le_rfl (mul_le_mul h.bl hx.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.bl)),
    add_le_add le_rfl (mul_le_mul h.bh hx.2 ((Nat.cast_nonneg _).trans hx.1) (Nat.cast_nonneg _))⟩

theorem density_positive (h : Contains s t b f) (T : Tape) (i : Bool) : 0 < density t b f 0 i T := by
  obtain ⟨h₁,h₂,_⟩ := numerator_bounds h T i
  have he := h₁.trans_le h₂
  exact pos_of_mul_pos_right (pos_of_mul_pos_right he (by positivity)) (by positivity)

private theorem psi_mono {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ u) (hv : y ≤ v) : ψ x y ≤ ψ u v := by
  rw [ψ,ψ,div_le_div_iff₀ (by positivity) (by have := hx.trans_le hu; have := hy.trans_le hv; positivity)]
  nlinarith only [mul_nonneg (mul_nonneg hx.le (hx.trans_le hu).le) (sub_nonneg.mpr hv),
    mul_nonneg (mul_nonneg hy.le (hy.trans_le hv).le) (sub_nonneg.mpr hu)]

private theorem psi_scale (a u v : ℝ) : ψ (a*u) (a*v) = a*ψ u v := by
  by_cases ha : a = 0
  · simp [ha,ψ]
  unfold ψ
  rw [←mul_add,mul_left_comm (2:ℝ) a,mul_mul_mul_comm,←mul_div_assoc,
      show a * a * (u * v) = a * (a * (u * v)) by ring,mul_div_mul_left _ _ ha]

private theorem floor_bounds (u v w : ℕ) (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ))
    (hw : 0 < (w:ℝ)) :
    ((u*v/(2*(u+v)*w):ℕ):ℝ)*w ≤ ψ u v ∧
    ψ u v ≤ (((u*v/(2*(u+v)*w):ℕ):ℝ)+1)*w := by
  have h₁ := Nat.div_mul_le_self (u*v) (2*(u+v)*w)
  have h₂ := Nat.lt_mul_div_succ (u*v) (show 0 < 2*(u+v)*w by exact_mod_cast
    (show 0 < 2*((u:ℝ)+v)*w by positivity))
  rw [ψ,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · rw [mul_assoc, mul_comm (w:ℝ)]
    exact_mod_cast h₁
  · rw [mul_assoc,mul_comm (w:ℝ),mul_comm (_+1 : ℝ)]
    exact_mod_cast h₂.le

theorem cost_bounds (h : Contains s t b f) (T : Tape) :
    (amount s false T:ℝ) ≤ (M:ℝ)*endCost t b f 0 T ∧
    (M:ℝ)*endCost t b f 0 T ≤ (amount s true T:ℝ)+1 := by
  have hw : (0:ℝ) < M^T.length := by norm_num [M]
  obtain ⟨a,c,d⟩ := numerator_bounds h T true
  obtain ⟨e,g,j⟩ := numerator_bounds h T false
  have hp := psi_mono a e c g
  have hq := psi_mono (a.trans_le c) (e.trans_le g) d j
  rw [psi_scale,psi_scale] at hp hq
  have hi := floor_bounds _ _ (M^T.length) a e (by push_cast;exact hw)
  have hj := floor_bounds _ _ (M^T.length) ((a.trans_le c).trans_le d)
    ((e.trans_le g).trans_le j) (by push_cast;exact hw)
  push_cast at hi hj
  constructor
  · exact le_of_mul_le_mul_right (by simpa only [mul_comm ((M:ℝ)^T.length),amount,endCost] using hi.1.trans hp) hw
  · exact le_of_mul_le_mul_right (by simpa only [mul_comm ((M:ℝ)^T.length),amount,endCost] using hq.trans hj.2) hw

end Band
end ThresholdHC.SharpConstants.Five.Fixed
end

noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed.Band
open Sparse (Policy Tape read fair)

private theorem lowerMin_le (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : lowerMin f n ≤ f i := by
  induction n with
  | zero => rw [show i = 0 by omega,lowerMin]
  | succ n ih =>
    rw [lowerMin]
    rcases h.eq_or_lt with rfl|hle
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

private theorem clamp (T : Tape) (i : ℕ) (b : Bool) :
    read T (min i T.length) b = read T i b := by
  rcases le_total i T.length with h|h
  · rw [min_eq_left h]
  · simp [Sparse.read,min_eq_right h,List.getElem?_eq_none h,List.eraseIdx_of_length_le h]

variable {s : Band} {t b f : ℝ}

theorem certificate (h : Contains s t b f) (r : ℕ) (a : Policy 5 r) (T : Tape) :
    (low s r T:ℝ) ≤ (M:ℝ)*fair 5 (endCost t b f 0) r a T ∧
    (M:ℝ)*fair 5 (endCost t b f 0) r a T ≤ (high s r a T:ℝ) := by
  induction r generalizing T with
  | zero =>
    rw [low,high,Sparse.fair,Nat.cast_add,Nat.cast_one]
    exact cost_bounds h T
  | succ r ih =>
    obtain ⟨i,a,c⟩ := a
    have H := ih a (read T i true)
    have G := ih c (read T i false)
    rw [low,high,Sparse.fair,←mul_div_assoc,mul_add]
    constructor
    · let F := fun j => low s r (read T j true) + low s r (read T j false)
      have hm := lowerMin_le (fun j => F j / 2) (min_le_right i.val T.length)
      have hh := Nat.le_trans (Nat.mul_le_mul_right 2 hm) (Nat.div_mul_le_self (F (min i.val T.length)) 2)
      unfold F at hh
      rw [clamp,clamp] at hh
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine le_trans ?_ (add_le_add H.1 G.1)
      exact_mod_cast hh
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine le_trans (add_le_add H.2 G.2) ?_
      have hh := Nat.lt_mul_div_succ (high s r a (read T i true) +
        high s r c (read T i false)) (by decide : 0 < 2)
      rw [Nat.mul_comm] at hh
      exact_mod_cast hh.le

theorem optimal (h : Contains s t b f) (r : ℕ) (a c : Policy 5 r) (T : Tape)
    (hc : check s r a T = true) :
    fair 5 (endCost t b f 0) r a T ≤ fair 5 (endCost t b f 0) r c T := by
  induction r generalizing T with
  | zero => simp [Sparse.fair]
  | succ r ih =>
    obtain ⟨i,a,a'⟩ := a
    obtain ⟨j,c,c'⟩ := c
    simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range] at hc
    by_cases he : min j.val T.length = min i.val T.length
    · have he' (b : Bool) : read T j b = read T i b := by
        rw [←clamp T j,he,clamp]
      rw [Sparse.fair,Sparse.fair,he',he']
      exact div_le_div_of_nonneg_right
        (add_le_add (ih _ _ _ hc.1.1) (ih _ _ _ hc.1.2)) (by norm_num)
    · have hv := hc.2 (min j.val T.length) (Nat.lt_succ_of_le (min_le_right _ _))
      simp only [Bool.or_eq_true,beq_iff_eq,he,false_or,decide_eq_true_eq,clamp] at hv
      have hl := (certificate h _ c (read T j true)).1
      have hr := (certificate h _ c' (read T j false)).1
      apply le_of_mul_le_mul_left _ (by norm_num [M] : (0:ℝ) < M)
      refine le_trans (certificate h _ _ T).2 ?_
      rw [Sparse.fair,←mul_div_assoc,mul_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine le_trans ?_ (add_le_add hl hr)
      exact_mod_cast hv

end ThresholdHC.SharpConstants.Five.Fixed.Band
end

/-!
# Exact posterior payments and Bayes loss

The first five equations are the normal equations of a diagonal quadratic.
Enumerating only the proposed sampling tree then identifies the exact
Bayes loss in both games. Optimality over all other trees was certified
by the interval comparisons above.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Sparse (fair)
open Band (ψ endCost)

structure Stationary (t b f : ℝ) (z : Pay) : Prop where
  A : z.A * (f + b*(1+15*t)) = 8*b*t
  B : z.B * (f + b*(1-t)*(1+3*t)) = 2*b*(1-t)*t
  C : z.C * (f + b*(1-t)*(1+t^2)) = b*(1-t)*t
  D : z.D * (2*(f+b*(1-t))) = b*(1-t)*t
  E : z.E * (2*(f+b*(1-t)^2)) = b*(1-t)^2*t

theorem stationary_mixture {t b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hb : 0 ≤ b) :
    Stationary t b 1 (mixturePay t b) := by
  have hw := sub_nonneg.mpr ht'
  constructor <;> simp only [mixturePay] <;> exact div_mul_cancel₀ _ (by positivity)

theorem stationary_best {t : ℝ} (ht : 0 ≤ t) :
    Stationary t 1 0 (bestPay t) := by
  constructor <;> simp only [bestPay,zero_add,one_mul] <;> field_simp

private def W (x y z : ℝ) := (x*(1/2+z-1)^2+y*(1/2+z)^2)/2

private theorem attainment (x y z : ℝ) (h : (x+y)*(1/2+z) = x) : ψ x y = W x y z := by
  by_cases hh : x+y = 0
  · rw [hh,zero_mul] at h
    rw [←h,zero_add] at hh
    simp [ψ,W,←h,hh]
  rw [ψ,W,div_eq_iff (by positivity),div_mul_eq_mul_div,eq_div_iff (by norm_num)]
  linear_combination -2*((x+y)*(1/2+z)-x)*h

private theorem tie_psi (x : ℝ) : ψ x x = x/4 := by
  by_cases hx : x = 0
  · simp [hx,ψ]
  unfold ψ
  rw [div_eq_iff (by rw [← two_mul]; exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hx))]
  ring

private def endpointPlan (t b f : ℝ) : ℝ :=
  (2*ψ (f+b*(1+31*t)) (f+b*(1-t)) +
    2*ψ (f+b*(1-t)) (f+b*(1-t)) +
    4*ψ (f+b*(1-t)*(1+7*t)) (f+b*(1-t)^2) +
    4*ψ (f+b*(1-t)^2) (f+b*(1-t)^2) +
    8*ψ (f+b*(1-t)^2*(1+t)) (f+b*(1-t)^3) +
    4*ψ (f+b*(1-t)*(1+t)^2) (f+b*(1-t)^3) +
    4*ψ (f+b*(1-t)*(1-t^2)) (f+b*(1-t)*(1-t^2)) +
    4*ψ (f+b*(1-t)*(1+t)) (f+b*(1-t)^2))/32

set_option maxHeartbeats 5000000 in
private theorem plan_expansion (t b f : ℝ) :
    fair 5 (endCost t b f 0) 5 (plan large).1 [] = endpointPlan t b f := by
  simp only [plan,ask,threeLeft,twoFresh,fresh,pay,Sparse.fair]
  norm_num [Sparse.read, endCost, Band.density, likelihood, Sparse.word, endpointPlan, ψ]
  ring

set_option maxHeartbeats 1800000 in
theorem plan_exact {z : Pay} {t b f : ℝ} (hz : Stationary t b f z) :
    fair 5 (endCost t b f 0) 5 (plan large).1 [] = f*P 0 z + b*P t z := by
  rw [plan_expansion,endpointPlan,tie_psi,tie_psi,tie_psi,
    attainment _ _ z.A (by linear_combination 2*hz.A),
    attainment _ _ z.B (by linear_combination 2*hz.B),
    attainment _ _ z.E (by linear_combination hz.E),
    attainment _ _ z.C (by linear_combination 2*hz.C),
    attainment _ _ z.D (by linear_combination hz.D)]
  unfold W P
  ring

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# A global supporting inequality for each five-flip game

The known-law rule below is linear near zero mass and constant elsewhere.
The linear coefficients are fitted at the least favourable mass. At that
mass the endpoint loss touches the target quadratic. Factoring out the
double root leaves terms with a manifestly nonpositive sum.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Set

set_option maxHeartbeats 600000 in
theorem known_root_exists : ∃ t : ℝ, KnownRoot t := by
  let x : ℝ := 12045975798853/10^15
  let y : ℝ := 12045975798855/10^15
  have hc : ContinuousOn localSlope (Icc x y) := by
    intro t ht
    have hn : 0 ≤ t := le_trans (by norm_num [x] : 0 ≤ x) ht.1
    unfold localSlope paymentDerivative P bestPay
    dsimp only
    fun_prop (disch := positivity)
  have hlo : 0 ≤ localSlope x := by
    have h := slope_bounds.1
    norm_num [localSlope, x, paymentDerivative, P, bestPay, slopeLo] at h ⊢
    linarith
  have hhi : localSlope y ≤ 0 := by
    have h := slope_bounds.2
    norm_num [localSlope, y, paymentDerivative, P, bestPay, slopeHi] at h ⊢
    linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [x,y] : x ≤ y) hc
    (show 0 ∈ Icc (localSlope y) (localSlope x) from ⟨hhi,hlo⟩)
  exact ⟨t,ht.1,ht.2,he⟩

def line (A B C t : ℝ) : Pay := ⟨A*t,B*t,C*t,t/2,t/2⟩

def tangentRule (t y : ℝ) := if y ≤ 1/38 then
  line (8/(1+15*t)) (2/(1+3*t)) (1/(1+t^2)) y else large

def knownValue (t : ℝ) := P t (bestPay t)/(1-slope*t)^2

private def remQ (A B C k : ℝ) :=
  A^2/16 - A + B^2/8 - B/2 + C^2/8 - C/4 - slope^2*k - 3/32
private def remR (A B C : ℝ) :=
  15*A^2/16 + B^2/4 + B/2 - C^2/8 + C/4 + 5/32
private def remS (B C : ℝ) := -3*B^2/8 + C^2/8 - 1/16

private def remainder (A B C k t y : ℝ) :=
  remQ A B C k + remR A B C*(y+2*t) +
  remS B C*(y^2+2*t*y+3*t^2) - C^2/8*(y^3+2*t*y^2+3*t^2*y+4*t^3)

set_option maxHeartbeats 1500000 in
private theorem tangent_factor {t A B C k : ℝ} (y : ℝ)
    (ha : A*(1+15*t) = 8) (hb : B*(1+3*t) = 2) (hc : C*(1+t^2) = 1)
    (he : P t (line A B C t) = k*(1-slope*t)^2)
    (hd : paymentDerivative t (line A B C t) + 2*slope*k*(1-slope*t) = 0) :
    P y (line A B C y) - k*(1-slope*y)^2 = (y-t)^2*remainder A B C k t y := by
  unfold remainder remQ remR remS
  simp only [P,line,paymentDerivative] at he hd ⊢
  linear_combination he + (y-t)*hd + (y-t)*t*A/8*ha +
    (y-t)*t*B*(1-t)/4*hb + (y-t)*t*C*(1-t)/4*hc

private theorem remainder_nonpos {t A B C k y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 13/1000)
    (hy : 0 ≤ y) (hy' : y ≤ 1/38) (hk : 0 ≤ k)
    (ha : 67/10 ≤ A ∧ A ≤ 68/10) (hb : 19/10 ≤ B ∧ B ≤ 2)
    (hc : 99/100 ≤ C ∧ C ≤ 1) : remainder A B C k t y ≤ 0 := by
  have hA := pow_le_pow_left₀ (by linarith : 0 ≤ A) ha.2 2
  have hB := pow_le_pow_left₀ (by linarith : 0 ≤ B) hb.2 2
  have hC := pow_le_pow_left₀ (by linarith : 0 ≤ C) hc.2 2
  have hq : remQ A B C k ≤ -4 := by
    unfold remQ
    linarith only [hA,hB,hC,ha.1,hb.1,hc.1,mul_nonneg (sq_nonneg slope) hk]
  have hr : remR A B C ≤ 48 := by
    unfold remR
    linarith only [hA,hB,hb.2,hc.2,sq_nonneg C]
  have hs : remS B C ≤ 0 := by
    unfold remS
    linarith only [pow_le_pow_left₀ (by norm_num) hb.1 2,hC]
  unfold remainder
  linarith only [hq, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ y+2*t),
    ht',hy',mul_nonpos_of_nonpos_of_nonneg hs (by positivity : 0 ≤ y^2+2*t*y+3*t^2),
    show 0 ≤ C^2/8*(y^3+2*t*y^2+3*t^2*y+4*t^3) by positivity]

private theorem large_estimate {y : ℝ} (h : 1/38 < y) (hy : y ≤ 1) :
    P y large ≤ 0.2505*(1-slope*y)^2 := by
  have hs : slope ≤ 184/1000 := slope_bounds.2.trans (by norm_num [slopeHi])
  have hw : (1-184/1000*y)^2 ≤ (1-slope*y)^2 :=
    pow_le_pow_left₀ (by linarith)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hs (by linarith)) _) _
  simp only [P,large]
  linarith only [h,hw,sq_nonneg y]

private theorem line_feasible {A B C y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1/38)
    (ha : 67/10 ≤ A ∧ A ≤ 68/10) (hb : 19/10 ≤ B ∧ B ≤ 2)
    (hc : 99/100 ≤ C ∧ C ≤ 1) : Feasible (line A B C y) y := by
  have hl := mul_le_mul_of_nonneg_right ha.1 hy
  have hu := mul_le_mul_of_nonneg_right ha.2 hy
  have hv := mul_le_mul_of_nonneg_right hb.2 hy
  have hw := mul_le_mul_of_nonneg_right hc.2 hy
  constructor <;> simp only [line]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right hb.1 hy]
  · linarith [mul_le_mul_of_nonneg_right hc.1 hy]
  · positivity
  · positivity
  · linarith
  · have h₁ : B*y/2+C*y/4+y/2/8+y/2/2 ≤ 1 := by linarith
    have h₂ : 1-A*y ≥ 1/2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₁ hy,
      mul_le_mul hl h₂ (by norm_num) (by linarith : 0 ≤ A*y),hy]

theorem KnownRoot.support {t : ℝ} (h : KnownRoot t) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Feasible (tangentRule t y) y ∧
    P y (tangentRule t y) ≤ max 0.2505 (knownValue t)*(1-slope*y)^2 := by
  rw [tangentRule]
  split_ifs with hsmall
  · have hl : 12/1000 ≤ t := (by norm_num : (12:ℝ)/1000 ≤ 12045975798853/10^15).trans h.tl
    have hu : t ≤ 13/1000 := h.th.trans (by norm_num)
    have ht : 0 ≤ t := by linarith
    have hs : 1-slope*t > 0 := by
      have hh := slope_bounds.2.trans (show slopeHi ≤ 1 by norm_num [slopeHi])
      linarith only [mul_le_mul_of_nonneg_right hh ht,hu]
    let A := 8/(1+15*t)
    let B := 2/(1+3*t)
    let C := 1/(1+t^2)
    have ha : 67/10 ≤ A ∧ A ≤ 68/10 := by
      unfold A
      rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
      constructor <;> linarith [h.th]
    have hb : 19/10 ≤ B ∧ B ≤ 2 := by
      unfold B
      rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
      constructor <;> linarith
    have hc : 99/100 ≤ C ∧ C ≤ 1 := by
      unfold C
      rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
      constructor <;> nlinarith
    have he : line A B C t = bestPay t := by
      simp only [A,B,C,line,bestPay]
      congr 1 <;> ring
    let k := knownValue t
    have hf : P t (line A B C t) = k*(1-slope*t)^2 := by
      rw [he]
      exact (div_mul_cancel₀ _ (by positivity)).symm
    have hg : paymentDerivative t (line A B C t) + 2*slope*k*(1-slope*t) = 0 := by
      apply mul_right_cancel₀ hs.ne'
      have hd := h.stationary
      rw [localSlope,←he,hf] at hd
      linarith only [hd]
    have hk : 0 ≤ k := by
      unfold k knownValue
      have hh : 0 ≤ P t (bestPay t) := by
        have h₀ : 0 ≤ 8*t/(1+15*t) := by positivity
        have h₁ : 8*t/(1+15*t) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h₂ : 2*t/(1+3*t) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have h₃ : t/(1+t^2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        have hw : 1-t ≤ 1 := by linarith
        have hw' : 0 ≤ 1-t := by linarith
        simp only [P,bestPay]
        have hbnd (r z a : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : z ≤ 1) (ha : 0 ≤ a) :
            r*(t*z-a*z^2) ≤ t := by
          exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (mul_nonneg ha (sq_nonneg _))).trans
            (mul_le_of_le_one_right ht hz)) hr).trans (mul_le_of_le_one_left ht hr')
        linarith only [hu,hbnd 1 _ ((1+15*t)/16) zero_le_one le_rfl h₁ (by positivity),
          hbnd ((1-t)/2) _ ((1+3*t)/4) (by positivity) (by linarith) h₂ (by positivity),
          hbnd ((1-t)/4) _ ((1+t^2)/2) (by positivity) (by linarith) h₃ (by positivity),
          hbnd ((1-t)/8) (t/2) 1 (by positivity) (by linarith) (by linarith) zero_le_one,
          hbnd ((1-t)^2/4) (t/2) 1 (by positivity) (by nlinarith) (by linarith) zero_le_one]
      positivity
    refine ⟨line_feasible hy hsmall ha hb hc,le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
    rw [←sub_nonpos]
    have h₁ := tangent_factor y (show A*(1+15*t) = 8 by exact div_mul_cancel₀ _ (by positivity))
      (show B*(1+3*t) = 2 by exact div_mul_cancel₀ _ (by positivity))
      (show C*(1+t^2) = 1 by exact div_mul_cancel₀ _ (by positivity)) hf hg
    exact h₁.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (remainder_nonpos ht hu hy hsmall hk ha hb hc))
  · exact ⟨by constructor <;> norm_num [large],
      (large_estimate (lt_of_not_ge hsmall) hy').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

private theorem double_root {t : ℝ} {z : Pay} (ht : 0 < t)
    (he : P t z = P 0 z*(1-slope*t)^2)
    (hd : paymentDerivative t z + 2*slope*P 0 z*(1-slope*t) = 0) (y : ℝ) :
    P y z - P 0 z*(1-slope*y)^2 = (-z.C^2/8-z.E/4)*y*(y-t)^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
  simp only [P,paymentDerivative] at he hd ⊢
  linear_combination y*(2*t-y)*he + t*y*(y-t)*hd

theorem CommonRoot.support {t b : ℝ} (h : CommonRoot t b) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    Feasible (mixturePay t b) y ∧
    P y (mixturePay t b) ≤ P 0 (mixturePay t b)*(1-slope*y)^2 := by
  have ht : 0.54 ≤ t := le_trans (by norm_num) h.tl
  have ht' : t ≤ 0.55 := h.th.trans (by norm_num)
  have hb : 0.025 ≤ b := le_trans (by norm_num) h.bl
  have hb' : b ≤ 0.026 := h.bh.trans (by norm_num)
  have hp : 0 < t := by linarith
  have hq : 0 < b := by linarith
  have hw : 0 < 1-t := by linarith
  let z := mixturePay t b
  have ha : 0.08 ≤ z.A ∧ z.A ≤ 0.12 := by
    simp only [z,mixturePay]
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> nlinarith [mul_le_mul hb ht (by norm_num) hq.le,
      mul_le_mul hb' ht' hp.le (by norm_num)]
  have hu : b*(1-t)*t ≤ 0.007 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (1-t)*t ≤ 1/4 by nlinarith [sq_nonneg (t-1/2)]) hq.le,hb']
  have hv : b*(1-t)^2*t ≤ 0.007 := by
    nlinarith only [hu,mul_nonneg (by positivity : 0 ≤ b*(1-t)*t) hp.le]
  have hB : z.B ≤ 0.014 := by
    simp only [z,mixturePay]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,show 0 ≤ b*(1-t)*(1+3*t) by positivity]
  have hC : z.C ≤ 0.007 := by
    simp only [z,mixturePay]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,show 0 ≤ b*(1-t)*(1+t^2) by positivity]
  have hD : z.D ≤ 0.004 := by
    simp only [z,mixturePay]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,show 0 ≤ b*(1-t) by positivity]
  have hE : z.E ≤ 0.004 := by
    simp only [z,mixturePay]
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv,show 0 ≤ b*(1-t)^2 by positivity]
  have he : 0 ≤ z.E := by simp only [z,mixturePay]; positivity
  constructor
  · change Feasible z y
    refine ⟨?_,?_,?_,?_,he,?_,?_⟩
    · linarith
    · simp only [z,mixturePay]; positivity
    · simp only [z,mixturePay]; positivity
    · simp only [z,mixturePay]; positivity
    · linarith
    · have h₁ : z.B/2+z.C/4+z.D/8+z.E/2 ≤ 0.02 := by linarith
      have h₂ : z.A*(1-z.A) ≥ 0.08*0.88 :=
        mul_le_mul ha.1 (by linarith) (by norm_num) (by linarith)
      linarith only [mul_le_mul_of_nonneg_left h₁ hy,h₂,hy']
  · rw [←sub_nonpos,double_root hp h.equal h.stationary]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [he,sq_nonneg z.C]) hy) (sq_nonneg _)

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# Passing the exact Bayes bounds to legal experiments

The small gap is sent to zero only after optimizing terminal payments.
This makes convergence uniform over the finitely many ordered sampling
trees, even for randomized procedures with unbounded terminal outputs.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Sparse (Policy Tape read word)
open MeasureTheory Set Filter Topology
open ThresholdHC.Tier6 (Gap)
attribute [local instance] Rule.space Rule.prob

namespace Band
variable {s : Band} {t b f : ℝ}

private theorem continuous_density (t b f : ℝ) (i : Bool) (T : Tape) :
    Continuous (fun δ => density t b f δ i T) := by
  have hw (w : List Bool) : Continuous (fun δ => word δ w) := by
    induction w with
    | nil => simp only [word]; exact continuous_const
    | cons a w ih => cases a <;> simp only [word] <;> fun_prop
  have hl (t : ℝ) : Continuous (fun δ => likelihood t δ i T) := by
    induction T with
    | nil => simp only [likelihood,List.map_nil,List.prod_nil]; exact continuous_const
    | cons w T ih =>
      have hc : Continuous (fun δ => word (if i then δ else -δ) w) := by
        cases i
        · exact (hw w).comp continuous_neg
        · exact hw w
      exact ((continuous_const.mul hc).add continuous_const).mul ih
  exact (continuous_const.mul (hl 0)).add (continuous_const.mul (hl _))

private theorem comparison (h : Contains s t b f) (r : ℕ) (a : Policy 5 r) (T : Tape) :
    ContinuousAt (fun δ => Sparse.fair 5 (endCost t b f δ) r a T) 0 ∧
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z : Sparse.Pay r,
      Sparse.fair 5 (endCost t b f δ) r a T ≤ f*loss 0 δ r a z T + b*loss t δ r a z T := by
  induction r generalizing T with
  | zero =>
    have hu := (continuous_density t b f true T).continuousAt (x := 0)
    have hv := (continuous_density t b f false T).continuousAt (x := 0)
    have he := add_pos (density_positive h T true) (density_positive h T false)
    constructor
    · exact (hu.mul hv).div (continuousAt_const.mul (hu.add hv))
        (mul_pos (by norm_num : (0:ℝ)<2) he).ne'
    filter_upwards [(hu.add hv).eventually (lt_mem_nhds he)] with δ hd z
    let u := density t b f δ true T
    let v := density t b f δ false T
    change 0 < u+v at hd
    let y : ℝ := z
    refine le_trans (b := (u*(y-1)^2+v*y^2)/2) ?_ (le_of_eq ?_)
    · change u*v/(2*(u+v)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg ((u+v)*y-u)]
    · unfold u v density y
      simp only [loss]
      ring
  | succ r ih =>
    obtain ⟨i,a,c⟩ := a
    obtain ⟨h₁,h₂⟩ := ih a (read T i true)
    obtain ⟨h₃,h₄⟩ := ih c (read T i false)
    refine ⟨(h₁.add h₃).div_const 2,?_⟩
    filter_upwards [h₂,h₄] with δ h₂' h₄' z
    obtain ⟨x,y⟩ := z
    rw [Sparse.fair,loss,loss]
    exact (div_le_div_of_nonneg_right (add_le_add (h₂' x) (h₄' y))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem limiting_bayes (h : Contains s t b f) (hc : check s 5 (plan large).1 [] = true)
    {z : Pay} (hz : Stationary t b f z) {c : ℝ} (hd : c < f*P 0 z + b*P t z) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a : Policy 5 5, ∀ x : Sparse.Pay 5,
      c < f*loss 0 δ 5 a x [] + b*loss t δ 5 a x [] := by
  let _ := Sparse.policies 5 5
  apply eventually_all.mpr
  intro a
  obtain ⟨h₁,h₂⟩ := comparison h 5 a []
  have h₃ := h₁.eventually (lt_mem_nhds (hd.trans_le ((plan_exact hz).symm.trans_le
    (optimal h _ _ a _ hc))))
  exact (h₃.and h₂).filter_mono nhdsWithin_le_nhds |>.mono fun δ h x => h.1.trans_le (h.2 x)

theorem known_contains (hr : KnownRoot t) : Contains knownBox t 1 0 := by
  have hl := hr.tl
  have hh := hr.th
  constructor <;> norm_num [knownBox,M] <;> linarith

theorem common_contains (hr : CommonRoot t b) : Contains commonBox t b 1 := by
  have hl := hr.tl
  have hh := hr.th
  have hbl := hr.bl
  have hbh := hr.bh
  constructor <;> norm_num [commonBox,M] <;> linarith

end Band

private theorem sq_sup_lower {g : ℝ → ℝ} (h : ∀ B ∈ Ico (5:ℝ) 6, g B ≤ commonHi^2)
    {B : ℝ} (hb : B ∈ Ico (5:ℝ) 6) : g B ≤ Real.sqrt (sSup (g '' Ico (5:ℝ) 6)) ^ 2 := by
  have bdd : BddAbove (g '' Ico (5:ℝ) 6) := by
    refine ⟨commonHi^2,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  have hv := le_csSup bdd (show g B ∈ g '' Ico (5:ℝ) 6 from ⟨B,hb,rfl⟩)
  rcases le_total 0 (sSup (g '' Ico (5:ℝ) 6)) with hp|hp
  · rw [Real.sq_sqrt hp]
    exact hv
  · exact (hv.trans hp).trans (sq_nonneg _)

private theorem known_le_K {B : ℝ} (hb : B ∈ Ico (5:ℝ) 6) : knownSq B ≤ K^2 := by
  refine sq_sup_lower (g := knownSq) (fun x hx => ?_) hb
  obtain ⟨hn,R,hR⟩ := common_nonempty hx.1 hx.2
  exact csInf_le ⟨0,fun _ e => e.1⟩ (show commonHi^2 ∈ knownBounds x from
      ⟨hn, fun μ hp => ⟨R,hR μ hp⟩⟩)

private theorem common_le_U {B : ℝ} (hb : B ∈ Ico (5:ℝ) 6) : commonSq B ≤ U^2 :=
  sq_sup_lower (g := commonSq) (fun _ hx =>
    csInf_le ⟨0,fun _ e => e.1⟩ (common_nonempty hx.1 hx.2)) hb

private theorem left_limit {g : ℝ → ℝ} {Y : ℝ} (hc : ContinuousAt g 6)
    (h : ∀ B ∈ Ico (5:ℝ) 6, Y ≤ g B) : Y ≤ g 6 := by
  have hh : Tendsto g (𝓝[<] (6:ℝ)) (𝓝 (g 6)) := hc.continuousWithinAt
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ B in 𝓝[<] (6:ℝ), (5:ℝ) < B from
      (lt_mem_nhds (by norm_num : (5:ℝ) < 6)).filter_mono nhdsWithin_le_nhds)]
    with B hl hu
  exact h B ⟨hu.le,hl⟩

private theorem at_six : ContinuousAt a 6 := by
  unfold a
  fun_prop (disch := norm_num)

theorem K_lower {t : ℝ} (h : KnownRoot t) :
    P t (bestPay t) ≤ K^2*(1-slope*t)^2 := by
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.tl],by linarith [h.th]⟩
  have hz := stationary_best ht.1
  by_contra! hbad
  obtain ⟨c,hc,hc'⟩ := exists_between hbad
  have hd := Band.limiting_bayes (Band.known_contains h) Band.check_known hz
    (by simpa using hc' : c < 0*P 0 (bestPay t) + 1*P t (bestPay t))
  obtain ⟨δ,h₁,h₂,h₃⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/4 ∧
      ∀ a : Policy 5 5, ∀ x : Sparse.Pay 5, c < loss t δ 5 a x [] from by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1/4 from (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds),hd]
      with δ hl hu hr
    exact ⟨hl,hu,fun a x => by simpa using hr a x⟩).exists
  let d : Gap := ⟨δ,h₁,by linarith⟩
  refine (not_le_of_gt hc) (left_limit (g := fun B => K^2*(1-a B*t)^2)
    (by have := at_six; fun_prop) ?_)
  intro B hB
  have hp : 0 < 1-a B*t := by
    have hh := (slope_range hB.1 hB.2).2
    linarith only [mul_le_mul_of_nonneg_right hh ht.1,ht.2]
  rw [←div_le_iff₀ (sq_pos_of_pos hp)]
  refine le_trans ?_ (known_le_K hB)
  apply le_csInf ⟨_,known_envelope hB.1 hB.2⟩
  rintro C ⟨_,hC⟩
  obtain ⟨R,hR⟩ := hC _ (pair_probability d ht)
  obtain ⟨hi,hb⟩ := loss_bound hB.1 hB.2 R d h₂.le ht hR
  have hv := integral_mono (integrable_const c) hi (fun ω => (h₃ (R.p ω) (R.z ω)).le)
  rw [integral_const,probReal_univ,one_smul] at hv
  exact (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hv.trans hb)

theorem U_lower {t b : ℝ} (h : CommonRoot t b) :
    P 0 (mixturePay t b) ≤ U^2 := by
  let z := mixturePay t b
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.tl],by linarith [h.th]⟩
  have hb : 0 ≤ b := by linarith [h.bl]
  have hz := stationary_mixture ht.1 ht.2 hb
  by_contra! hbad
  have hbad' : U^2*(1+b*(1-slope*t)^2) < 1*P 0 z + b*P t z := by
    change U^2 < P 0 z at hbad
    have hp := mul_lt_mul_of_pos_right hbad (show 0 < 1+b*(1-slope*t)^2 by positivity)
    have he : P t z = P 0 z*(1-slope*t)^2 := h.equal
    rw [he]
    linarith only [hp]
  obtain ⟨c,hc,hc'⟩ := exists_between hbad'
  have hd := Band.limiting_bayes (Band.common_contains h) Band.check_common hz hc'
  obtain ⟨δ,h₁,h₂,h₃⟩ := (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1/4 ∧
      ∀ a : Policy 5 5, ∀ x : Sparse.Pay 5, c < loss 0 δ 5 a x [] + b*loss t δ 5 a x [] from by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1/4 from (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)).filter_mono nhdsWithin_le_nhds),hd]
      with δ hl hu hr
    exact ⟨hl,hu,fun a x => by simpa using hr a x⟩).exists
  let d : Gap := ⟨δ,h₁,by linarith⟩
  refine (not_le_of_gt hc) (left_limit (g := fun B => U^2*(1+b*(1-a B*t)^2))
    (by have := at_six; fun_prop) ?_)
  intro B hB
  have hp : 0 < 1+b*(1-a B*t)^2 := by positivity
  rw [←div_le_iff₀ hp]
  refine le_trans ?_ (common_le_U hB)
  apply le_csInf ⟨_,common_nonempty hB.1 hB.2⟩
  rintro C ⟨_,R,hR⟩
  let L := fun s ω => loss s δ 5 (R.p ω) (R.z ω) []
  have hr (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Integrable (L s) R.ν ∧ (∫ ω, L s ω ∂R.ν) ≤ C*(1-a B*s)^2 :=
    loss_bound hB.1 hB.2 R d h₂.le hs (hR _ (pair_probability d hs))
  obtain ⟨hi,ha⟩ := hr 0 (by norm_num)
  obtain ⟨hj,hj'⟩ := hr t ht
  have hk : Integrable (fun ω => L 0 ω + b*L t ω) R.ν := hi.add (hj.const_mul _)
  have hv := integral_mono (integrable_const c) hk (fun ω => (h₃ (R.p ω) (R.z ω)).le)
  rw [integral_const,probReal_univ,one_smul,integral_add hi (hj.const_mul _),integral_const_mul] at hv
  rw [div_le_iff₀ hp]
  linarith only [hv,ha,mul_le_mul_of_nonneg_left hj' hb]

end ThresholdHC.SharpConstants.Five.Fixed
end
