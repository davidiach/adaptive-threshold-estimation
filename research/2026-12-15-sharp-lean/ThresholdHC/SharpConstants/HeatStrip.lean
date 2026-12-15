import ThresholdHC.SharpConstants.HeatWalk

/-!
# An effective strip for the heat walk

Direct rational induction suffices for the uniform strip. The centered
two-step residual for the Q recurrence has constant sign on each of two
polynomial barriers. The error term is the reciprocal of the row index.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.HeatStrip
open Real

def low (t y : ℝ) := 1 - y^2/3 + y^4/15 - y^6/105 + y^8/945 - y^10/10395 - t^2
def high (t y : ℝ) := 1 - y^2/3 + y^4/15 - y^6/105 + y^8/945 + t^2

private theorem powers {y : ℝ} (hy : y^2 ≤ 2) :
    y^4 ≤ 2*y^2 ∧ y^6 ≤ 2*y^4 ∧ y^8 ≤ 2*y^6 ∧ y^10 ≤ 2*y^8 ∧
    y^4 ≤ 4 ∧ y^6 ≤ 8 ∧ y^8 ≤ 16 ∧ y^10 ≤ 32 := by
  have a : y^4 ≤ 2*y^2 := by linarith only [mul_le_mul_of_nonneg_right hy (sq_nonneg y)]
  have b : y^6 ≤ 2*y^4 := by linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ y^4 by positivity)]
  have c : y^8 ≤ 2*y^6 := by linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ y^6 by positivity)]
  have d : y^10 ≤ 2*y^8 := by linarith only [mul_le_mul_of_nonneg_right hy (show 0 ≤ y^8 by positivity)]
  exact ⟨a,b,c,d,by linarith,by linarith,by linarith,by linarith⟩

private theorem chain {t p q : ℝ} (h : t^2 ≤ 1/1024) (hp : -3 ≤ p) (hq : -4 ≤ q) :
    -4 ≤ p + t^2*q := by linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

private theorem last {t p q : ℝ} (h : t^2 ≤ 1/1024) (hp : 1/3 ≤ p) (hq : -4 ≤ q) :
    0 ≤ p + t^2*q := by linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg t)]

set_option maxHeartbeats 800000 in
private theorem low_step (y t : ℝ) (hy : y^2 ≤ 2) (_ht : 0 ≤ t) (ht' : t^2 ≤ 1/1024) :
    (1+t*(y+t)) * (t*(y+t)*low t (y+t)) ≤
      2*t^2 + (1-t*(y-t)) * (t*(y-t)*low t (y-t)) := by
  obtain ⟨a,b,c,_,d,e,f,_⟩ := powers hy
  rw [←sub_nonneg]
  have h : 0 ≤ (2*y^10/315 - 2*y^8/63 + 8*y^6/45 - 2*y^4/3 + 7*y^2/3 + 1/3) +
    t^2*((y^8/21 - 8*y^6/45 + 8*y^4/15 - 4*y^2/5 + 19/15) +
    t^2*((4*y^6/45 - 4*y^4/21 + 8*y^2/35 - 2/35) +
    t^2*((y^4/21 - 8*y^2/189 + 8/945) + t^2*((2*y^2/315 - 2/2079) + t^2/10395)))) := by
    rw [show t^2/10395=t^2*(1/10395) by ring]
    have w : 0 ≤ y^10 := by positivity
    have x : 0 ≤ y^8 := by positivity
    have z : 0 ≤ y^6 := by positivity
    have v : 0 ≤ y^4 := by positivity
    apply last ht' (by linarith [sq_nonneg y])
    apply chain ht' (by linarith)
    apply chain ht' (by linarith [sq_nonneg y])
    apply chain ht' (by linarith)
    exact chain ht' (by linarith [sq_nonneg y]) (by norm_num)
  convert mul_nonneg (show 0 ≤ 2*t^2 by positivity)
    (add_nonneg (show 0 ≤ y^12/10395 by positivity) (mul_nonneg (sq_nonneg t) h)) using 1
  unfold low
  ring

set_option maxHeartbeats 800000 in
private theorem high_step (y t : ℝ) (hy : y^2 ≤ 2) (_ht : 0 ≤ t) (ht' : t^2 ≤ 1/1024) :
    2*t^2 + (1-t*(y-t)) * (t*(y-t)*high t (y-t)) ≤
      (1+t*(y+t)) * (t*(y+t)*high t (y+t)) := by
  obtain ⟨_,b,_,_,d,_,_,_⟩ := powers hy
  rw [←sub_nonneg]
  have h : 0 ≤ (y^8/21 - 8*y^6/45 + 2*y^4/3 - y^2/3 + 5/3) +
    t^2*((2*y^6/9 - 8*y^4/15 + 4*y^2/5 + 11/15) +
    t^2*((2*y^4/9 - 8*y^2/35 + 2/35) + t^2*((y^2/21 - 8/945) + t^2/945))) := by
    rw [show t^2/945=t^2*(1/945) by ring]
    have x : 0 ≤ y^8 := by positivity
    have z : 0 ≤ y^6 := by positivity
    have v : 0 ≤ y^4 := by positivity
    exact last ht' (by linarith) (chain ht' (by linarith [sq_nonneg y])
      (chain ht' (by linarith) (chain ht' (by linarith [sq_nonneg y]) (by norm_num))))
  convert mul_nonneg (show 0 ≤ 2*t^2 by positivity)
    (add_nonneg (show 0 ≤ y^10/945 by positivity) (mul_nonneg (sq_nonneg t) h)) using 1
  unfold high
  ring

theorem q_bounds {m s : ℕ} (hm : 1024 ≤ m) (hs : s ≤ m+2) {t : ℝ} (ht : 0 < t)
    (htm : (m:ℝ)*t^2 = 1) (hy : s*t ≤ 1.4) :
    t*(s*t)*low t (s*t) ≤ heatQ m s ∧ heatQ m s ≤ t*(s*t)*high t (s*t) := by
  have ht' : t^2 ≤ 1/1024 := by
    have hm' : (1024:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [htm,mul_le_mul_of_nonneg_right hm' (sq_nonneg t)]
  induction s using Nat.twoStepInduction with
  | zero => simp [heatQ]
  | one =>
    have hl := low_step 0 t (by norm_num) ht.le ht'
    have hh := high_step 0 t (by norm_num) ht.le ht'
    have fl : low t (-t) = low t t := by unfold low; ring
    have fh : high t (-t) = high t t := by unfold high; ring
    simp only [zero_add,zero_sub,fl,fh] at hl hh
    rw [heatQ,Nat.cast_one,one_mul,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      linarith only [hl,show (m:ℝ)*t^2*(t^2*low t t) = 1*(t^2*low t t) by rw [htm]]
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      linarith only [hh,show (m:ℝ)*t^2*(t^2*high t t) = 1*(t^2*high t t) by rw [htm]]
  | more s ih _ =>
    push_cast at hy ⊢
    obtain ⟨hl,hh⟩ := ih (by omega) (by linarith)
    have h : ((s+1:ℝ)*t)^2 ≤ 2 := by
      have hw : 0 ≤ (s+1:ℝ)*t := by positivity
      have he : (s+1:ℝ)*t ≤ 1.4 := by linarith
      linarith only [pow_le_pow_left₀ hw he 2]
    have a := low_step ((s+1:ℝ)*t) t h ht.le ht'
    have b := high_step ((s+1:ℝ)*t) t h ht.le ht'
    rw [show (s+1:ℝ)*t+t=(s+2:ℝ)*t by ring, show (s+1:ℝ)*t-t=s*t by ring,
      show 1 - t*(s*t) = ((m:ℝ)-s)*t^2 by linarith,
      show 1 + t*((s+2:ℝ)*t) = ((m:ℝ)+s+2)*t^2 by linarith] at a b
    have hs' : (s:ℝ) ≤ m := by exact_mod_cast (show s ≤ m by omega)
    have hp : 0 ≤ ((m:ℝ)-s)*t^2 := by have := sub_nonneg.mpr hs'; positivity
    rw [heatQ,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      linarith only [a,mul_le_mul_of_nonneg_left hl hp]
    · apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
      linarith only [b,mul_le_mul_of_nonneg_left hh hp]

private theorem inner {t y : ℝ} (ht : t^2 ≤ 1/1024) (hy : y^2 ≤ 1.69) :
    y^2 * high t y < 1 := by
  let z := 1.69-y^2
  have hz : 0 ≤ z := sub_nonneg.mpr hy
  have h : 0 < z^5/945 + 11*z^4/18900 + 30721*z^3/945000 + 1450733*z^2/13500000 +
    23043773089*z/75600000000 + 64113182579/37800000000000 := by positivity
  unfold z at h
  unfold high
  linarith only [h, mul_le_mul_of_nonneg_left ht (sq_nonneg y)]

private theorem outer {t y : ℝ} (ht : t^2 ≤ 1/1024) (hy : 1.7161 ≤ y^2) (hy' : y^2 ≤ 2) :
    1 < y^2 * low t y := by
  obtain ⟨_,_,_,_,_,a,_,b⟩ := powers hy'
  have h : 0 < -y^10/10395 + 92839*y^8/103950000 - 8306789921*y^6/1039500000000 +
      550447178165719*y^4/10395000000000000 - 25203775975498096241*y^2/103950000000000000000 +
      605962863765727170408199/1039500000000000000000000 := by
    linarith only [a,b,hy',show 0 ≤ y^4 by positivity, show 0 ≤ y^8 by positivity]
  unfold low
  linarith only [mul_nonneg (sub_nonneg.mpr hy) h.le,mul_le_mul_of_nonneg_left ht (sq_nonneg y)]

theorem scale {m : ℕ} (hm : 1024 ≤ m) :
    0 < (√(m:ℝ))⁻¹ ∧ (√(m:ℝ))⁻¹ ≤ 1/32 ∧ (m:ℝ)*((√(m:ℝ))⁻¹)^2 = 1 ∧
    ((√(m:ℝ))⁻¹)^2 ≤ 1/1024 := by
  have hm' : (1024:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have h : 32 ≤ √(m:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  rw [inv_pow, Real.sq_sqrt hm0.le]
  exact ⟨by positivity,by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h,
    mul_inv_cancel₀ hm0.ne',by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hm'⟩

theorem heat_inner {n s : ℕ} (hn : 1023 ≤ n) (hs : s ≤ n+2)
    (hy : (s:ℝ)/√(n+1:ℝ) ≤ 1.30) : 0 < heatRaw n s := by
  let t := (√((n+1:ℕ):ℝ))⁻¹
  obtain ⟨ht,_,hm,he⟩ := scale (show 1024 ≤ n+1 by omega)
  have hy' : (s:ℝ)*t ≤ 1.30 := by unfold t; rw [←div_eq_mul_inv]; push_cast; assumption
  have hq := (q_bounds (s:=s) (show 1024 ≤ n+1 by omega) (by omega) ht hm
    (hy'.trans (by norm_num))).2
  have ha := inner (y:=s*t) he (by
    linarith only [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht.le) hy' 2])
  rw [heatRaw,div_pos_iff_of_pos_right (by positivity),sub_pos]
  unfold t at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg s)]

theorem heat_outer {n s : ℕ} (hn : 1023 ≤ n) (hs : s ≤ n+2)
    (hy : 1.31 ≤ (s:ℝ)/√(n+1:ℝ)) : heatRaw n s < 0 := by
  let t := (√((n+1:ℕ):ℝ))⁻¹
  obtain ⟨ht,ht',hm,he⟩ := scale (show 1024 ≤ n+1 by omega)
  have hy' : 1.31 ≤ (s:ℝ)*t := by unfold t; rw [←div_eq_mul_inv]; push_cast; assumption
  clear hy
  induction s using Nat.twoStepInduction with
  | zero => norm_num at hy'
  | one => unfold t at hy'; norm_num only [Nat.cast_one,one_mul] at hy'; linarith
  | more s ih _ =>
    by_cases h : (s+2:ℕ)*t ≤ (1.4:ℝ)
    · have hq := (q_bounds (s:=s+2) (show 1024 ≤ n+1 by omega) (by omega) ht hm h).1
      have ha := outer (y:=(s+2:ℕ)*t) he
        (by linarith only [pow_le_pow_left₀ (by norm_num) hy' 2])
        (by linarith only [pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) ht.le) h 2])
      rw [heatRaw]
      apply div_neg_of_neg_of_pos _ (by positivity)
      rw [sub_neg]
      unfold t at ha
      linarith only [ha,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (s+2))]
    · apply heatRaw_outward n s (by omega)
      apply le_of_lt (ih (by omega) ?_)
      have ht0 : t ≤ 1/32 := ht'
      push_cast at h
      linarith

end ThresholdHC.SharpConstants.HeatStrip
end
