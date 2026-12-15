import ThresholdHC.SharpConstants.FiveOptimal
import ThresholdHC.SharpConstants.FiveRootCommon

/-!
# Exact five-flip game values and optimal policies

The budget interval is half-open. The attaining policies use five flips
on every branch. The least favourable limiting experiments are approached
as the smaller gap goes to zero and the budget tends to six from below.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open Set MeasureTheory
open ThresholdHC.Tier6 (Gap)

def optimalKnownPay (t : ℝ) : Pay := if t ≤ 1/32 then bestPay t else large

/- Clearing the positive denominator of the score derivative gives a degree
twelve polynomial. The large linear term dominates its increasing terms
throughout the full small-mass range, not just in the root enclosure. -/
private def num (t : ℝ) :=
  16*slope + t*(576*slope-302) + t^2*(6656*slope-4893) + t^3*(25079*slope-26348) +
  t^4*(31896*slope-35420) + t^5*(12892*slope-12232) + t^6*(28100*slope+2358) +
  t^7*(28276-66330*slope) + t^8*(4276*slope+24732) - t^9*(32796*slope+1962) +
  t^10*(9756*slope+17415) - t^11*(3645*slope+16200) + 8100*slope*t^12

set_option maxHeartbeats 5000000 in
private theorem num_zero {t : ℝ} (ht : 0 ≤ t) (h : localSlope t = 0) : num t = 0 := by
  have he : num t = localSlope t*(32*(1+3*t)^2*(1+15*t)^2*(1+t^2)^2) := by
    simp only [num,localSlope,paymentDerivative,P,bestPay]
    field_simp
    ring
  rw [he,h,zero_mul]

private theorem pdiff {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/32) (n : ℕ) :
    y^(n+1)-x^(n+1) ≤ (1/16)^n * (y-x) := by
  have hd := sub_nonneg.mpr hxy
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul ih hy (hx.trans hxy) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hx (by linarith : x ≤ 1/16) n) (hxy.trans hy) hx
        (by positivity)) hd
    rw [pow_succ y (n+1),pow_succ x (n+1),pow_succ (1/16:ℝ) n]
    rw [←pow_succ x n] at h₂
    linarith only [h₁,h₂]

set_option maxHeartbeats 1200000 in
private theorem num_decreases {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1/32) :
    num y < num x := by
  have hs : slope ≤ 1/5 := slope_bounds.2.trans (by norm_num [slopeHi])
  have hs' : 0 ≤ slope := le_trans (by norm_num [slopeLo]) slope_bounds.1
  have hp (n : ℕ) := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy.le n)
  have hlo (n : ℕ) := mul_nonneg hs' (hp n)
  have hhi (n : ℕ) := mul_le_mul_of_nonneg_right hs (hp n)
  have h := pdiff hx hxy.le hy
  unfold num
  linarith only [hxy,hhi 1,hp 2,hhi 2,hp 3,hhi 3,hp 4,hhi 4,hp 5,hhi 5,
    hhi 6,hlo 7,hhi 8,hp 9,hlo 9,hhi 10,hp 11,hlo 11,hhi 12,h 5,h 6,h 7,h 9,h 11]

theorem KnownRoot.unique {t : ℝ} (h : KnownRoot t) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) (1/32)) (he : localSlope y = 0) : y = t := by
  have ht : 0 ≤ t := by linarith [h.tl]
  have ht' : t ≤ 1/32 := by linarith [h.th]
  rcases lt_trichotomy y t with hl|hl|hl
  · have hh := num_decreases hy.1 hl ht'
    rw [num_zero ht h.stationary,num_zero hy.1 he] at hh
    exact (lt_irrefl _ hh).elim
  · exact hl
  · have hh := num_decreases ht hl hy.2
    rw [num_zero ht h.stationary,num_zero hy.1 he] at hh
    exact (lt_irrefl _ hh).elim

set_option maxHeartbeats 1500000 in
private theorem Stationary.excess_A {t b f : ℝ} {z : Pay} (hz : Stationary t b f z)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hb : 0 ≤ b) (hf : 0 ≤ f) (y : Pay) :
    (f+b*(1+15*t))/16*(y.A-z.A)^2 ≤
      f*P 0 y+b*P t y - (f*P 0 z + b*P t z) := by
  have hw := sub_nonneg.mpr hu
  have e : f*P 0 y+b*P t y - (f*P 0 z + b*P t z) =
      (f+b*(1+15*t))/16*(y.A-z.A)^2 +
      ((f+b*(1-t)*(1+3*t))/8*(y.B-z.B)^2 +
       (f+b*(1-t)*(1+t^2))/8*(y.C-z.C)^2 +
       (f+b*(1-t))/8*(y.D-z.D)^2 +
       (f+b*(1-t)^2)/4*(y.E-z.E)^2) := by
    unfold P
    linear_combination (y.A-z.A)/8*hz.A + (y.B-z.B)/4*hz.B +
      (y.C-z.C)/4*hz.C + (y.D-z.D)/8*hz.D + (y.E-z.E)/4*hz.E
  rw [e]
  exact le_add_of_nonneg_right (by positivity)

private theorem best_minimizes {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (z : Pay) :
    P t (bestPay t) ≤ P t z := by
  have h := (stationary_best ht).excess_A ht hu zero_le_one le_rfl z
  simp only [zero_mul,zero_add,one_mul] at h
  exact sub_nonneg.mp (le_trans (by positivity) h)

private theorem best_feasible {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/32) :
    Feasible (bestPay t) t := by
  let z := bestPay t
  have ha : 5*t ≤ z.A ∧ z.A ≤ 8/47 := by
    simp only [z,bestPay]
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> nlinarith
  have hb : z.B ≤ 2*t := by
    simp only [z,bestPay]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : z.C ≤ t := by
    simp only [z,bestPay]
    rw [div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ t^3 by positivity]
  have hd : z.D = t/2 := rfl
  have he : z.E = t/2 := rfl
  change Feasible z t
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linarith
  · simp only [z,bestPay]; positivity
  · simp only [z,bestPay]; positivity
  · rw [hd]; positivity
  · rw [he]; positivity
  · linarith
  · have h₁ : z.B/2+z.C/4+z.D/8+z.E/2 ≤ 1 := by linarith
    have h₂ := mul_le_mul ha.1 (show 1/2 ≤ 1-z.A by linarith)
      (by norm_num) (by linarith : 0 ≤ z.A)
    linarith only [mul_le_mul_of_nonneg_left h₁ ht,h₂,ht]

theorem KnownRoot.value {t : ℝ} (h : KnownRoot t) : K^2 = knownValue t := by
  have hk : 0.2505 < K^2 := by nlinarith only [decimal_bounds.1]
  have hu := K_upper (k := max 0.2505 (knownValue t)) (le_trans (by norm_num : (0:ℝ) ≤ 0.2505) (le_max_left _ _))
    (tangentRule t) (fun _ hy => h.support hy.1 hy.2)
  have ht : 0 ≤ t := by linarith [h.tl]
  have hs : 1-slope*t > 0 := by
    have hh := slope_bounds.2.trans (show slopeHi ≤ 1 by norm_num [slopeHi])
    linarith only [mul_le_mul_of_nonneg_right hh ht,h.th]
  exact le_antisymm ((le_max_iff.mp hu).resolve_left (not_le_of_gt hk))
    ((div_le_iff₀ (sq_pos_of_pos hs)).mpr (K_lower h))

theorem CommonRoot.value {t b : ℝ} (h : CommonRoot t b) : U^2 = P 0 (mixturePay t b) := by
  have hp : 0 ≤ P 0 (mixturePay t b) := by
    let z := mixturePay t b
    change 0 ≤ P 0 z
    have e : P 0 z = 1/4 + z.A^2/16 + z.B^2/8 + z.C^2/8 + z.D^2/8 + z.E^2/4 := by
      unfold P
      ring
    rw [e]
    positivity
  exact le_antisymm (U_upper hp _ (fun _ hy => h.support hy.1 hy.2)) (U_lower h)

/-- The explicit payments from the known-law five-flip rule. -/
theorem optimal_known_support {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    Feasible (optimalKnownPay y) y ∧
    P y (optimalKnownPay y) ≤ K^2*(1-slope*y)^2 := by
  obtain ⟨t,h⟩ := known_root_exists
  have hk : 0.2505 < K^2 := by nlinarith only [decimal_bounds.1]
  have he := h.support hy.1 hy.2
  rw [← h.value, max_eq_right hk.le] at he
  rw [optimalKnownPay]
  split_ifs with hs
  · exact ⟨best_feasible hy.1 hs,(best_minimizes hy.1 hy.2 _).trans he.2⟩
  · rw [tangentRule,ite_eq_right (by linarith : ¬ y ≤ 1/38)] at he
    exact he

/-- Among endpoint laws with the known-law payments the worst mass
is unique. This is a statement on the closed endpoint problem. -/
theorem KnownRoot.unique_max {t : ℝ} (h : KnownRoot t) {y : ℝ}
    (hy : y ∈ Icc (0:ℝ) 1) (he : P y (optimalKnownPay y) = K^2*(1-slope*y)^2) :
    y = t := by
  have hk : 0.2505 < K^2 := by nlinarith only [decimal_bounds.1]
  have hw : 0 < 1-slope*y := by
    have hh := slope_bounds.2.trans (show slopeHi ≤ 1/5 by norm_num [slopeHi])
    linarith only [mul_le_mul_of_nonneg_right hh hy.1,hy.2]
  have hh := h.support hy.1 hy.2
  rw [← h.value, max_eq_right hk.le] at hh
  by_cases hs : y ≤ 1/38
  · have hp : 0 < y := by
      by_contra! hbad
      have hy₀ := le_antisymm hbad hy.1
      rw [hy₀] at he
      norm_num [optimalKnownPay,bestPay,P] at he
      linarith only [he,hk]
    rw [optimalKnownPay,ite_eq_left (by linarith : y ≤ 1/32)] at he
    have hg := (stationary_best hy.1).excess_A hy.1 hy.2 zero_le_one le_rfl (tangentRule t y)
    simp only [zero_mul,zero_add,one_mul] at hg
    have hd : (tangentRule t y).A = (bestPay y).A := by
      by_contra hne
      have hp' : 0 < (1+15*y)/16*((tangentRule t y).A-(bestPay y).A)^2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [hp',hg,he,hh.2]
    have ht : 0 ≤ t := by linarith [h.tl]
    simp only [tangentRule,ite_eq_left hs,line,bestPay] at hd
    field_simp at hd
    linarith only [hd]
  · have he' : P y large = K^2*(1-slope*y)^2 := by
      rw [tangentRule,ite_eq_right hs] at hh
      have hb : P y (optimalKnownPay y) ≤ P y large := by
        rw [optimalKnownPay]
        split_ifs
        · exact best_minimizes hy.1 hy.2 _
        · exact le_rfl
      exact le_antisymm hh.2 (he ▸ hb)
    have h₀ : P y large ≤ 0.2505*(1-slope*y)^2 := by
      have ha : slope ≤ 184/1000 := slope_bounds.2.trans (by norm_num [slopeHi])
      have hw' : (1-184/1000*y)^2 ≤ (1-slope*y)^2 :=
        pow_le_pow_left₀ (by linarith only [hy.2]) (sub_le_sub_left (mul_le_mul_of_nonneg_right ha hy.1) _) _
      simp only [P,large]
      linarith only [lt_of_not_ge hs,hw',sq_nonneg y]
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hk (sq_pos_of_pos hw)) (he'.symm.trans_le h₀)).elim

set_option maxHeartbeats 1500000 in
theorem CommonRoot.unique {t b r c : ℝ} (h : CommonRoot t b) (g : CommonRoot r c) :
    t = r ∧ b = c := by
  have ht : 0 < t := by linarith [h.tl]
  have hu : t < 1 := by linarith [h.th]
  have hb : 0 < b := by linarith [h.bl]
  have hr : 0 < r := by linarith [g.tl]
  have hw : 0 < 1-r := by linarith [g.th]
  have hc : 0 < c := by linarith [g.bl]
  let z := mixturePay t b
  let v := mixturePay r c
  have eq : P 0 z = P 0 v := h.value.symm.trans g.value
  have hv : P t v ≤ P t z := by
    have he : P t z = P 0 z*(1-slope*t)^2 := h.equal
    rw [he,eq]
    exact (g.support ht.le hu.le).2
  have gap := (stationary_mixture ht.le hu.le hb.le).excess_A ht.le hu.le hb.le zero_le_one v
  change (1+b*(1+15*t))/16*(v.A-z.A)^2 ≤ 1*P 0 v+b*P t v - (1*P 0 z + b*P t z) at gap
  rw [eq] at gap
  have hA : v.A = z.A := by
    by_contra hh
    have hp : 0 < (1+b*(1+15*t))/16*(v.A-z.A)^2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))
    linarith only [hp,gap,mul_le_mul_of_nonneg_left hv hb.le]
  have he : P t v = P 0 v*(1-slope*t)^2 := by
    have hh : P t z = P 0 z*(1-slope*t)^2 := h.equal
    rw [←eq,←hh]
    rw [hA,sub_self] at gap
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at gap
    exact le_antisymm hv (le_of_mul_le_mul_left (by linarith only [gap]) hb)
  have he' : P r v = P 0 v*(1-slope*r)^2 := g.equal
  have hd : paymentDerivative r v + 2*slope*P 0 v*(1-slope*r) = 0 := g.stationary
  have htr : t = r := by
    by_contra hne
    have hE : 0 < v.E := by simp only [v,mixturePay]; positivity
    have hneg : (-v.C^2/8-v.E/4)*t*(t-r)^2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [sq_nonneg v.C,hE]) ht)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hz : (-v.C^2/8-v.E/4)*t*(t-r)^2 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
      simp only [P,paymentDerivative] at he he' hd ⊢
      linear_combination r^2*he - t*(2*r-t)*he' - r*t*(t-r)*hd
    exact hneg.ne hz
  refine ⟨htr,?_⟩
  simp only [v,z,mixturePay,←htr] at hA
  field_simp at hA
  linarith only [hA]

theorem exact_window :
    (∃ t : ℝ, KnownRoot t ∧ K^2 = P t (bestPay t)/(1-slope*t)^2) ∧
    (∃ t b : ℝ, CommonRoot t b ∧ U^2 = P 0 (mixturePay t b)) := by
  obtain ⟨t,h⟩ := known_root_exists
  obtain ⟨r,b,g⟩ := common_root_exists
  exact ⟨⟨t,h,h.value⟩,⟨r,b,g,g.value⟩⟩

theorem same_tree (v z : Pay) : (plan v).1 = (plan z).1 := rfl

/-- The window values are attained by the same five-flip sampling tree.
The known-law payments depend on one scalar of the gap law. The common
payments are fixed even as the budget varies. -/
theorem exact_policies :
    (∀ B ∈ Ico (5:ℝ) 6, ∀ (μ : Measure Gap) [IsProbabilityMeasure μ],
       (deterministic (optimalKnownPay (mass μ slope))).covers μ B (K^2)) ∧
    ∃ t b : ℝ, CommonRoot t b ∧ ∀ B ∈ Ico (5:ℝ) 6, ∀ (μ : Measure Gap) [IsProbabilityMeasure μ],
       (deterministic (mixturePay t b)).covers μ B (U^2) := by
  obtain ⟨t,b,h⟩ := common_root_exists
  refine ⟨?_,t,b,h,?_⟩
  · intro B hB μ hμ
    exact full_window (sq_nonneg K) optimalKnownPay
      (fun _ hy => optimal_known_support hy) hB.1 hB.2 μ
  intro B hB μ hμ
  refine full_window (sq_nonneg U) (fun _ => mixturePay t b) ?_ hB.1 hB.2 μ
  intro y hy
  rw [h.value]
  exact h.support hy.1 hy.2

end ThresholdHC.SharpConstants.Five.Fixed
end
