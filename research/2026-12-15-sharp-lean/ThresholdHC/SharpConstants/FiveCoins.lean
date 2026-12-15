import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.Modulus
import ThresholdHC.SharpConstants.Sparse

/-!
# Five flips and the endpoint comparison

Here x is the drift magnitude and a is 1 minus the clipping threshold.
The comparison works for 0 < a ≤ 1/5, which includes the five-flip
window. The conditional changes and unanimous outcomes do not require
any smoothness of the drift law.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five

def phi (a x : ℝ) := max 0 (1-(1-a)/x)/a
def g₅ (x : ℝ) := ((1+x)/2)^5 - ((1-x)/2)^5
def g₃ (x : ℝ) := ((1+x)/2)^3 - ((1-x)/2)^3
def h₅ (x : ℝ) := ((1+x)/2)^5 + ((1-x)/2)^5
def h₃ (x : ℝ) := ((1+x)/2)^3 + ((1-x)/2)^3

theorem reach_identities (x : ℝ) :
    let h := fun j : ℕ => ((1+x)/2)^j + ((1-x)/2)^j
    h 1 - h 2 = (1-x^2)/2 ∧ h 2 - h 3 = (1-x^2)/4 ∧
    h 3 - h 4 = (1-x^4)/8 := by
  intro h; unfold h
  exact ⟨by ring,by ring,by ring⟩

private theorem phi_le {a x y : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5)
    (hx : 0 < x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : 1-4*(1-x) ≤ y) :
    phi a x ≤ y := by
  rw [phi,div_le_iff₀ ha,max_le_iff]
  refine ⟨mul_nonneg hy ha.le,?_⟩
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hx]
  have h₁ := mul_le_mul_of_nonneg_right hy' ha.le
  have h₂ := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr hx')
  linarith only [mul_le_mul_of_nonneg_right h₁ hx.le,h₂,mul_nonneg ha.le (sq_nonneg (1-x))]

theorem drift_bounds {a x : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5)
    (hx : 0 < x) (hx' : x ≤ 1) :
    0 ≤ phi a x ∧ phi a x ≤ x^4 ∧ x^4 ≤ x^2 ∧ (x^2 + phi a x)/2 ≤ g₅ x ∧
      g₅ x ≤ g₃ x ∧ g₃ x ≤ x ∧ h₅ x ≤ (1+15*g₅ x)/16 ∧ h₃ x ≤ (1+3*g₃ x)/4 := by
  have ht := sub_nonneg.mpr hx'
  have h₂ := pow_le_one₀ hx.le hx' (n := 2)
  have h₃' := pow_le_one₀ hx.le hx' (n := 3)
  have h₄ := pow_le_one₀ hx.le hx' (n := 4)
  refine ⟨div_nonneg (le_max_left _ _) ha.le,phi_le ha ha' hx hx' (by positivity) ?_,
    pow_le_pow_of_le_one hx.le hx' (by norm_num),?_,?_,?_,?_,?_⟩
  · linarith only [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ x^2+2*x+3 by positivity)]
  · suffices phi a x ≤ 2*g₅ x - x^2 by linarith
    apply phi_le ha ha' hx hx' <;> unfold g₅
    · linarith only [mul_nonneg hx.le (show 0 ≤ x^4+10*(x-2/5)^2+17/5 by positivity)]
    · have hp : 0 ≤ 24-3*x-11*x^2-x^3-x^4 := by linarith
      linarith only [mul_nonneg ht hp]
  · unfold g₅ g₃
    linarith only [mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr h₂))
      (show 0 ≤ 7+x^2 by positivity)]
  · unfold g₃
    linarith only [mul_nonneg hx.le (sub_nonneg.mpr h₂)]
  · unfold h₅ g₅
    have hp : 0 ≤ 3*x^2-4*x+5 := by nlinarith
    linarith only [mul_nonneg (mul_nonneg hx.le (show 0 ≤ 3-x by linarith))
      (mul_nonneg ht hp)]
  · unfold h₃ g₃
    linarith only [mul_nonneg (mul_nonneg hx.le ht) (show 0 ≤ 3-x by linarith)]

structure Pay where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ

structure Feasible (z : Pay) (t : ℝ) : Prop where
  A : 0 ≤ z.A
  B : 0 ≤ z.B
  C : 0 ≤ z.C
  D : 0 ≤ z.D
  E : 0 ≤ z.E
  size : z.A + z.B/2 + z.C/4 + z.D/8 + z.E/4 ≤ 1/4
  cover : t*(z.B/2 + z.C/4 + z.D/8 + z.E/2) ≤ z.A*(1-z.A)/2

def P (t : ℝ) (z : Pay) :=
  1/4 - (t*z.A - (1+15*t)/16*z.A^2) -
    (1-t)/2*(t*z.B-(1+3*t)/4*z.B^2) -
    (1-t)/4*(t*z.C-(1+t^2)/2*z.C^2) -
    (1-t)/8*(t*z.D-z.D^2) - (1-t)^2/4*(t*z.E-z.E^2)

/-- The true expected payment with positive signs. -/
def mean (z : Pay) (u v y g j : ℝ) :=
  z.A*g + (1-u)/2*z.B*j + (1-u)/4*z.C*y + (1-v)/8*z.D*y + (1-u)^2/4*z.E*y

/-- Only the pair of independent fresh flips uses a signed first moment. -/
def second (z : Pay) (u v h l w : ℝ) :=
  z.A^2*h + (1-u)/2*z.B^2*l + (1-u)/4*z.C^2*((1+w^2)/2) +
    (1-v)/8*z.D^2 + (1-u)^2/4*z.E^2

private theorem reach_loss {r R z t b h : ℝ} (hr : 0 ≤ r) (hr' : r ≤ R)
    (hb : t*z-h*z^2 ≤ b) (hh : 0 ≤ h) :
    R*(t*z-h*z^2) - r*b ≤ (R-r)*t*z := by
  linarith only [mul_le_mul_of_nonneg_left hb hr,
    mul_nonneg (sub_nonneg.mpr hr') (mul_nonneg hh (sq_nonneg z))]

theorem endpoint_bound {z : Pay} {t u v y g j h l m b w : ℝ}
    (hz : Feasible z t) (ht : 0 ≤ t) (htv : t ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (hg : (t+u)/2 ≤ g) (hj : g ≤ j) (hy : j ≤ y) (hy' : y ≤ 1)
    (hh : h ≤ (1+15*g)/16) (hl : l ≤ (1+3*j)/4)
    (hm : |m| ≤ 1) (hw : |w| ≤ y) (hb : |m/4-b| ≤ 1/4-mean z u v y g j) :
    m^2/4 - m*b + second z u v h l w ≤ P t z := by
  have hsign : m^2/4 - m*b ≤ 1/4-mean z u v y g j := by
    rw [show m^2/4-m*b = m*(m/4-b) by ring]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hb))
  have hw' : w^2 ≤ y^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  obtain ⟨hA,hB,hC,hD,hE,hsize,hcover⟩ := hz
  have hA' : z.A ≤ 1 := by linarith
  have hB' : z.B ≤ 1 := by linarith
  have hC' : z.C ≤ 1 := by linarith
  have h₁ : t*z.A - (1+15*t)/16*z.A^2 + z.A*(1-z.A)/2*(u-t) ≤
      z.A*g-z.A^2*h := by
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg z.A),
      mul_le_mul_of_nonneg_left hg (mul_nonneg hA (sub_nonneg.mpr hA')),
      mul_nonneg (show 0 ≤ g-t by linarith) (sq_nonneg z.A)]
  have h₂ := reach_loss (r := (1-u)/2) (R := (1-t)/2) (z := z.B) (t := t)
    (b := z.B*j - z.B^2*l) (h := (1+3*t)/4) (by linarith) (by linarith) (by
      linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg z.B),
        mul_nonneg (show 0 ≤ j-t by linarith)
          (mul_nonneg hB (show 0 ≤ 1-3/4*z.B by linarith))]) (by positivity)
  have h₃' := reach_loss (r := (1-u)/4) (R := (1-t)/4) (z := z.C) (t := t)
    (b := z.C*y - z.C^2*((1+w^2)/2)) (h := (1+t^2)/2) (by linarith) (by linarith) (by
      have ha : 0 ≤ 1-z.C*(y+t)/2 := by nlinarith
      linarith only [mul_nonneg (mul_nonneg hC (show 0 ≤ y-t by linarith)) ha,
        mul_le_mul_of_nonneg_left hw' (sq_nonneg z.C)]) (by positivity)
  have h₄ := reach_loss (r := (1-v)/8) (R := (1-t)/8) (z := z.D) (t := t)
    (b := z.D*y-z.D^2) (h := 1) (by linarith) (by linarith)
    (by linarith only [mul_le_mul_of_nonneg_left (show t ≤ y by linarith) hD]) zero_le_one
  have h₅' := reach_loss (r := (1-u)^2/4) (R := (1-t)^2/4) (z := z.E) (t := t)
    (b := z.E*y-z.E^2) (h := 1) (by positivity) (by nlinarith)
    (by linarith only [mul_le_mul_of_nonneg_left (show t ≤ y by linarith) hE]) zero_le_one
  have hd := mul_le_mul_of_nonneg_right hvu (mul_nonneg ht hD)
  have he := mul_nonneg (mul_nonneg (show 0 ≤ u-t by linarith) (show 0 ≤ u+t by linarith))
    (mul_nonneg ht hE)
  unfold second P
  unfold mean at hsign
  linarith only [hsign,h₁,h₂,h₃',h₄,h₅',hd,he,
    mul_le_mul_of_nonneg_right hcover (show 0 ≤ u-t by linarith)]

end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip upper certificates

Linear payments at small t and fixed payments elsewhere suffice for
the displayed decimal enclosures. Each loss deficit is written as a
sum of positive terms over its whole interval.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five

def slope := 1 - 2/Real.sqrt 6
def knownLo : ℝ := 50051400053413317/100000000000000000
def knownHi : ℝ := 25025700026706659/50000000000000000
def commonLo : ℝ := 5005477153321761/10000000000000000
def commonHi : ℝ := 50054771533217611/100000000000000000
def slopeLo : ℝ := 9175170953613698363/50000000000000000000
def slopeHi : ℝ := 18350341907227396727/100000000000000000000

theorem slope_bounds : slopeLo ≤ slope ∧ slope ≤ slopeHi := by
  have hp := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 6)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)
  unfold slope slopeLo slopeHi
  rw [le_sub_comm,sub_le_comm,div_le_iff₀ hp,le_div_iff₀ hp]
  constructor <;> nlinarith

def linear (t : ℝ) : Pay := ⟨6775701038867*t/1000000000000, 965122474099*t/500000000000, 3124546611*t/3125000000, t/2, t/2⟩
def large : Pay := ⟨1/6,0,0,0,0⟩
def known (t : ℝ) : Pay := if t ≤ 1/40 then linear t else large
def common : Pay := ⟨9139551883071633/100000000000000000, 155018705354673/12500000000000000, 125929593899533/20000000000000000, 315914122502171/100000000000000000, 4384994453/3051757812500⟩

theorem known_feasible {t : ℝ} (ht : 0 ≤ t) : Feasible (known t) t := by
  unfold known
  split_ifs with h
  · constructor <;> simp only [linear] <;> nlinarith
  · constructor <;> norm_num [large]

theorem common_feasible {t : ℝ} (ht : t ≤ 1) : Feasible common t := by
  constructor <;> norm_num [common]
  linarith

set_option maxHeartbeats 800000 in
private theorem small_upper {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/40) :
    P t (linear t) < knownHi^2*(1-slopeHi*t)^2 := by
  have h : 0 ≤ 1/40-t := sub_nonneg.mpr hu
  rw [← sub_pos,show knownHi^2*(1-slopeHi*t)^2 - P t (linear t) =
      (t-60229879/5000000000)^2 *
        (9762791524311585321/78125000000000000000*t^3 + 1045108573184841437403026071511/781250000000000000000000000000*t^2 +
        11031827400975899380415748110396646055949/244140625000000000000000000000000000000*(1/40-t) + 35360369113655808627555323149564845529874242407118103044282512238326138649/25000000000000000000000000000000000000000000000000000000000000000000000000) +
      (t-60229879/5000000000+441087590325970274139636052821204666822463592390827353930402493366493471/125000000000000000000000000000000000000000000000000000000000000000000000000000000000)^2 +
      6294172554500334937266241415087412871516238907378927252570690748461241310304383550529683946280746715717132363745513882132011987546692436129714372159/15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by
    unfold knownHi slopeHi P linear
    ring]
  positivity

private theorem large_upper {t : ℝ} (ht : 1/40 < t) :
    P t large < knownHi^2*(1-slopeHi*t)^2 := by
  have h : 0 < t-1/40 := sub_pos.mpr ht
  rw [← sub_pos,show knownHi^2*(1-slopeHi*t)^2 - P t large =
      210892332467162941838327185771693418814948631787543044282512238326138649/25000000000000000000000000000000000000000000000000000000000000000000000000*(t-1/40)^2 +
      24553168228010192572185436449996988718083034498530395044282512238326138649/500000000000000000000000000000000000000000000000000000000000000000000000000*(t-1/40) +
      194300157595909784564343116464556156160083287459223398542610144935247841/360000000000000000000000000000000000000000000000000000000000000000000000000000 by
    unfold knownHi slopeHi P large
    ring]
  positivity

set_option maxHeartbeats 800000 in
private theorem common_upper' {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    P t common < commonHi^2*(1-slopeHi*t)^2 := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr hu
  rw [← sub_pos,show commonHi^2*(1-slopeHi*t)^2 - P t common =
      (t-2740214351504217002085509/5000000000000000000000000)^2 *
        (1165358248506933298969297618089/3200000000000000000000000000000000*t + 224822710529122982596660098990072469949571948992223684809/100000000000000000000000000000000000000000000000000000000000000000000000000) +
      17700818272893556749257541445348281114130871014253287602526209615556135971938583451939350972739218844229471/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*(1-t) +
      7065084591219824164905842529603997321901320091813307002002227065656515748761911261939350972739218844229471/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*t by
    unfold commonHi slopeHi P common
    ring]
  rcases ht.eq_or_lt with he|he
  · subst t
    norm_num
  · positivity

private theorem slope_sq {a b t : ℝ} (h : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-b*t)^2 ≤ (1-a*t)^2 := by
  have hb' : b*t ≤ 1 := (mul_le_of_le_one_left ht hb).trans hu
  exact pow_le_pow_left₀ (sub_nonneg.mpr hb')
    (sub_le_sub_left (mul_le_mul_of_nonneg_right h ht) _) _

theorem upper_bounds {a t : ℝ} (ha : a ≤ slopeHi) (ht : 0 ≤ t) (hu : t ≤ 1) :
    P t (known t) < knownHi^2*(1-a*t)^2 ∧ P t common < commonHi^2*(1-a*t)^2 := by
  have h := slope_sq ha (by norm_num [slopeHi]) ht hu
  refine ⟨lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _)),
    (common_upper' ht hu).trans_le (mul_le_mul_of_nonneg_left h (sq_nonneg _))⟩
  unfold known
  split_ifs with ht'
  · exact small_upper ht ht'
  · exact large_upper (lt_of_not_ge ht')

end ThresholdHC.SharpConstants.Five
end

noncomputable section
/-!
# Five-flip Bayes certificates

All quantities here are natural numbers. The adaptive recursion minimizes
over all existing labels, including spoiled labels, and one fresh label.
The fixed-point scale rounds down at the leaves and on averaging.
-/
namespace ThresholdHC.SharpConstants.Five
open Sparse

structure Prior where
  num : ℕ
  den : ℕ
  fair : ℕ
  mixed : ℕ
  scale : ℕ

def knownPrior : Prior := ⟨60229879,5000000000,0,1,1⟩
def commonPrior : Prior := ⟨5480428703,10000000000,5000000000,129030759,5000000000⟩

def Prior.factor (p : Prior) (b : Bool) (w : List Bool) :=
  p.den-p.num+p.num*(if w.all (· == b) then 2^w.length else 0)

def Prior.numLike (p : Prior) (T : Tape) (b : Bool) :=
  p.fair*p.den^T.length + p.mixed*(T.map (p.factor b)).prod

def Prior.denLike (p : Prior) (T : Tape) := p.scale*p.den^T.length

def precision : ℕ := 10^22

def Prior.leaf (p : Prior) (T : Tape) :=
  let u := p.numLike T true
  let v := p.numLike T false
  precision*u*v/(2*(u+v)*p.denLike T)

def lowerMin (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => min (f (n+1)) (lowerMin f n)

def Prior.bellman (p : Prior) : ℕ → Tape → ℕ
  | 0,T => p.leaf T
  | r+1,T => lowerMin (fun i =>
      (p.bellman r (read T i true) + p.bellman r (read T i false))/2) T.length

set_option maxHeartbeats 3000000 in
theorem known_check : 2494079763822886412273 ≤ knownPrior.bellman 5 [] := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem common_check : 2557786108116114193040 ≤ commonPrior.bellman 5 [] := by
  decide +kernel

end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip lower certificates for the payment tree

An endpoint law for the known-law problem and a weighted pair of laws
for the common-rule problem. Completing the five squares simultaneously
proves the inequalities for arbitrary real payments.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five

def witness : ℝ := 60229879/5000000000
def mixPoint : ℝ := 5480428703/10000000000
def mixWeight : ℝ := 129030759/5000000000

set_option maxHeartbeats 1200000 in
theorem known_lower (z : Pay) :
    knownLo^2 * (1-slope*witness)^2 < P witness z := by
  have hs : (1-slope*witness)^2 ≤ (1-slopeLo*witness)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (le_trans
      (mul_le_mul_of_nonneg_right slope_bounds.2 (by norm_num [witness]))
      (by norm_num [witness,slopeHi])))
      (sub_le_sub_left (mul_le_mul_of_nonneg_right slope_bounds.1 (by norm_num [witness])) _) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [← sub_pos,show P witness z - knownLo^2*(1-slopeLo*witness)^2 =
      1180689637/16000000000 * (z.A - 481839032/5903448185)^2 +
      25591415875026936077/200000000000000000000 * (z.B - 120459758/5180689637)^2 +
      123512172724404441562219481561/1000000000000000000000000000000 * (z.C - 301149395000000000/25003627638324354641)^2 +
      4939770121/40000000000 * (z.D - 60229879/10000000000)^2 +
      24401328848324354641/100000000000000000000 * (z.E - 60229879/10000000000)^2 +
      914130993636947686262458506778142994050865600381089640381208208216838675095724324943831752374040645121438116364951/95588658538969904961860755340152593705625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by
    unfold P witness knownLo slopeLo
    ring]
  positivity

set_option maxHeartbeats 1400000 in
theorem mixture_lower (z : Pay) :
    commonLo^2 * (1+mixWeight*(1-slope*mixPoint)^2) <
      P 0 z + mixWeight*P mixPoint z := by
  have hs : (1-slope*mixPoint)^2 ≤ (1-slopeLo*mixPoint)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (le_trans
      (mul_le_mul_of_nonneg_right slope_bounds.2 (by norm_num [mixPoint]))
      (by norm_num [mixPoint,slopeHi])))
      (sub_le_sub_left (mul_le_mul_of_nonneg_right slope_bounds.1 (by norm_num [mixPoint])) _) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num [mixWeight] : 0 ≤ mixWeight)) _)
      (sq_nonneg _))
  rw [← sub_pos,show P 0 z + mixWeight*P mixPoint z -
      commonLo^2*(1+mixWeight*(1-slopeLo*mixPoint)^2) =
      12379493143580426731/160000000000000000000 * (z.A - 5657151001547804616/61897465717902133655)^2 +
      515419598631586591848439140107/4000000000000000000000000000000 * (z.B - 6391974322347565078959426738/515419598631586591848439140107)^2 +
      5075831751253168727300444851833680430407/40000000000000000000000000000000000000000 * (z.C - 31959871611737825394797133690000000000/5075831751253168727300444851833680430407)^2 +
      50583163714806524423/400000000000000000000 * (z.D - 3195987161173782539479713369/1011663274296130488460000000000)^2 +
      502635649986891461690520286631/2000000000000000000000000000000 * (z.E - 14444491839221540394352281856319569593/10052712999737829233810405732620000000000)^2 +
      8306768893016908287895486343796993132641815372152636722593565609089394571596720242355486060808915636060972865736350819771550932729810675665129566416014663961794000879963390218790885511739516178729194688949761671673199483/3549296674163880673967349339350620475821964417453190492181588557245158090448402027966698362366847957670797189018601463585942791742698005375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by
    unfold P mixWeight mixPoint commonLo slopeLo
    ring]
  positivity

theorem common_lower (z : Pay) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, commonLo^2 * (1-slope*t)^2 < P t z := by
  by_cases h : commonLo^2 < P 0 z
  · exact ⟨0,by norm_num,by simpa using h⟩
  refine ⟨mixPoint,by norm_num [mixPoint],?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ mixWeight by norm_num [mixWeight])
  linarith only [mixture_lower z,le_of_not_gt h]

end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip estimates for arbitrary gap and sign laws

The risk here is in the moment representation of the five scoring
opportunities. The only sign-dependent second moment comes from
the pair of independent new flips. No finiteness hypothesis on the
support or on the inverse moment is used.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five
open MeasureTheory
open ThresholdHC.Tier6 (Gap modulus clippedGap)

def drift (d : Gap) : ℝ := 2*d.val

private theorem drift_bounds' (d : Gap) : 0 < drift d ∧ drift d ≤ 1 := by
  unfold drift; constructor <;> linarith [d.property.1,d.property.2]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

def mass (a : ℝ) := ∫ d, phi a (drift d) ∂μ

def risk (m : Gap → ℝ) (z : Pay) : ℝ :=
  let u := ∫ d, drift d ^ 2 ∂μ
  let v := ∫ d, drift d ^ 4 ∂μ
  let f := fun d => mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d))
  (∫ d, m d ∂μ)^2 / 4 - (∫ d, m d ∂μ) * (∫ d, m d * f d ∂μ) +
    second z u v (∫ d, h₅ (drift d) ∂μ) (∫ d, h₃ (drift d) ∂μ)
      (∫ d, m d * drift d ∂μ)

private theorem bounded_integrable {f : Gap → ℝ} (hf : Measurable f)
    (h : ∀ d, 0 ≤ f d ∧ f d ≤ 1) : Integrable f μ :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ h)

private theorem basic {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5) (d : Gap) :
    0 ≤ phi a (drift d) ∧ phi a (drift d) ≤ 1 ∧
    0 ≤ g₅ (drift d) ∧ g₅ (drift d) ≤ 1 ∧
    0 ≤ g₃ (drift d) ∧ g₃ (drift d) ≤ 1 := by
  obtain ⟨hl,hu⟩ := drift_bounds' d
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,_⟩ := drift_bounds ha ha' hl hu
  have hh := pow_le_one₀ hl.le hu (n := 4)
  exact ⟨h₁,h₂.trans hh,(by positivity : 0 ≤ (drift d^2 + phi a (drift d))/2).trans h₄,
    h₅.trans (h₆.trans hu),by linarith [sq_nonneg (drift d)],h₆.trans hu⟩

private theorem phi_integrable {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5) :
    Integrable (fun d => phi a (drift d)) μ :=
  bounded_integrable μ (by unfold phi drift; fun_prop)
    (fun d => ⟨(basic ha ha' d).1,(basic ha ha' d).2.1⟩)

theorem mass_bounds {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5) :
    0 ≤ mass μ a ∧ mass μ a ≤ 1 := by
  refine ⟨integral_nonneg (fun d => (basic ha ha' d).1),?_⟩
  have h := integral_mono (phi_integrable μ ha ha') (integrable_const (1:ℝ))
    (fun d => (basic ha ha' d).2.1)
  simpa [mass] using h

theorem mass_modulus {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5) :
    1-a*mass μ a = modulus μ ((1-a)/2) := by
  have h (d : Gap) : clippedGap ((1-a)/2) d = 1-a*phi a (drift d) := by
    rw [phi,mul_div_cancel₀ _ ha.ne',clippedGap,drift,
      show (1-a)/2/d.val = (1-a)/(2*d.val) by ring]
    rcases le_total ((1-a)/(2*d.val)) 1 with hp|hp
    · rw [min_eq_right hp,max_eq_right (sub_nonneg.mpr hp)]; ring
    · rw [min_eq_left hp,max_eq_left (sub_nonpos.mpr hp),sub_zero]
  unfold modulus
  simp_rw [h]
  rw [integral_sub (integrable_const _) ((phi_integrable μ ha ha').const_mul a),
    integral_const,probReal_univ,one_smul,integral_const_mul]
  rfl

private theorem affine_bound {f g : Gap → ℝ} {a b : ℝ}
    (hg : Integrable g μ)
    (h : ∀ d, 0 ≤ f d ∧ f d ≤ (1+b*g d)/a) :
    (∫ d, f d ∂μ) ≤ (1+b*(∫ d, g d ∂μ))/a := by
  have hi : Integrable (fun d => (1+b*g d)/a) μ :=
    ((integrable_const _).add (hg.const_mul b)).div_const a
  apply (integral_mono_of_nonneg (ae_of_all _ (fun d => (h d).1)) hi (ae_of_all _ (fun d => (h d).2))).trans_eq
  rw [integral_div,integral_add (integrable_const _) (hg.const_mul b),integral_const_mul,
    integral_const,probReal_univ,one_smul]

omit [IsProbabilityMeasure μ] in
private theorem mean_integral {z : Pay} {u v : ℝ}
    (hi : Integrable drift μ)
    (hg : Integrable (fun d => g₅ (drift d)) μ)
    (hj : Integrable (fun d => g₃ (drift d)) μ) :
    let f := fun d => mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d))
    Integrable f μ ∧ (∫ d, f d ∂μ) =
      mean z u v (∫ d, drift d ∂μ) (∫ d, g₅ (drift d) ∂μ) (∫ d, g₃ (drift d) ∂μ) := by
  intro f
  have ha := hg.const_mul z.A
  have hb := hj.const_mul ((1-u)/2*z.B)
  have hc := hi.const_mul ((1-u)/4*z.C)
  have hd := hi.const_mul ((1-v)/8*z.D)
  have he := hi.const_mul ((1-u)^2/4*z.E)
  refine ⟨(((ha.add hb).add hc).add hd).add he,?_⟩
  unfold f mean
  rw [integral_add (by exact ((ha.add hb).add hc).add hd) he,
    integral_add (by exact (ha.add hb).add hc) hd,integral_add (by exact ha.add hb) hc,
    integral_add ha hb]
  simp only [integral_const_mul]

private theorem mean_le {a t u v : ℝ} {z : Pay} (ha : 0 < a) (ha' : a ≤ 1/5)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : Feasible z t) (d : Gap) :
    mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d)) ≤ 1/4 := by
  obtain ⟨hl,hh⟩ := drift_bounds' d
  obtain ⟨_,_,hg,hg',hj,hj'⟩ := basic ha ha' d
  obtain ⟨hA,hB,hC,hD,hE,hs,_⟩ := hz
  have hp := sub_nonneg.mpr hu'
  have hq := sub_nonneg.mpr hv'
  have he : (1-u)^2 ≤ 1 := pow_le_one₀ hp (sub_le_self _ hu)
  unfold mean
  have h₁ := mul_le_of_le_one_right hA hg'
  have h₂ := mul_le_of_le_one_right (show 0 ≤ (1-u)/2*z.B by positivity) hj'
  have h₃' := mul_le_of_le_one_right (show 0 ≤ (1-u)/4*z.C by positivity) hh
  have h₄ := mul_le_of_le_one_right (show 0 ≤ (1-v)/8*z.D by positivity) hh
  have h₅' := mul_le_of_le_one_right (show 0 ≤ (1-u)^2/4*z.E by positivity) hh
  linarith only [hs,h₁,h₂,h₃',h₄,h₅',mul_nonneg hu hB,mul_nonneg hu hC,
    mul_nonneg hv hD,mul_le_mul_of_nonneg_right he hE]

omit [IsProbabilityMeasure μ] in
private theorem signed_integral {m : Gap → ℝ} (hm : ∀ d, |m d| ≤ 1)
    {f : Gap → ℝ} (hf : Integrable f μ) (hn : ∀ d, 0 ≤ f d) :
    |∫ d, m d*f d ∂μ| ≤ ∫ d, f d ∂μ := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hf
  exact ae_of_all _ fun d => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn d)]
    exact mul_le_of_le_one_left (hn d) (hm d)

set_option maxHeartbeats 900000 in
theorem endpoint_law {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/5)
    {m : Gap → ℝ} (hm : Measurable m) (hm' : ∀ d, |m d| ≤ 1)
    {z : Pay} (hz : Feasible z (mass μ a)) : risk μ m z ≤ P (mass μ a) z := by
  let u := ∫ d, drift d ^ 2 ∂μ
  let v := ∫ d, drift d ^ 4 ∂μ
  let f := fun d => mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d))
  have h (d : Gap) := drift_bounds ha ha' (drift_bounds' d).1 (drift_bounds' d).2
  have hi := phi_integrable μ ha ha'
  have hx : Integrable drift μ := bounded_integrable μ (by unfold drift; fun_prop)
    (fun d => ⟨(drift_bounds' d).1.le,(drift_bounds' d).2⟩)
  have hg : Integrable (fun d => g₅ (drift d)) μ := bounded_integrable μ
    (by unfold g₅ drift; fun_prop) (fun d => ⟨(basic ha ha' d).2.2.1,(basic ha ha' d).2.2.2.1⟩)
  have hj : Integrable (fun d => g₃ (drift d)) μ := bounded_integrable μ
    (by unfold g₃ drift; fun_prop) (fun d => (basic ha ha' d).2.2.2.2)
  have hr (k : ℕ) : Integrable (fun d => drift d ^ k) μ := bounded_integrable μ
    (by unfold drift; fun_prop) (fun d => ⟨pow_nonneg (drift_bounds' d).1.le _,
      pow_le_one₀ (drift_bounds' d).1.le (drift_bounds' d).2⟩)
  have hu : 0 ≤ u := integral_nonneg (fun d => sq_nonneg _)
  have hv : 0 ≤ v := integral_nonneg (fun d => pow_nonneg (drift_bounds' d).1.le _)
  have hu' : u ≤ 1 := by
    simpa [u] using integral_mono (hr 2) (integrable_const (1:ℝ))
      (fun d => pow_le_one₀ (drift_bounds' d).1.le (drift_bounds' d).2)
  have hv' : v ≤ u := integral_mono (hr 4) (hr 2) (fun d => (h d).2.2.1)
  have hm₀ : Integrable m μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun d => by rw [Real.norm_eq_abs]; exact hm' d)
  have hmi := mean_integral (z := z) (u := u) (v := v) μ hx hg hj
  refine endpoint_bound (g := ∫ d, g₅ (drift d) ∂μ) (j := ∫ d, g₃ (drift d) ∂μ)
    (y := ∫ d, drift d ∂μ) hz (mass_bounds μ ha ha').1
    (integral_mono hi (hr 4) (fun d => (h d).2.1)) hv' hu' ?_
    (integral_mono hg hj (fun d => (h d).2.2.2.2.1))
    (integral_mono hj hx (fun d => (h d).2.2.2.2.2.1)) ?_ ?_ ?_ ?_
    (signed_integral μ hm' hx (fun d => (drift_bounds' d).1.le)) ?_
  · have hh : Integrable (fun d => (drift d ^ 2 + phi a (drift d))/2) μ :=
      ((hr 2).add hi).div_const _
    have hl := integral_mono hh hg (fun d => (h d).2.2.2.1)
    rw [integral_div,integral_add (hr 2) hi,add_comm] at hl
    exact hl
  · simpa using integral_mono hx (integrable_const (1:ℝ)) (fun d => (drift_bounds' d).2)
  · refine affine_bound μ hg (fun d => ⟨?_,(h d).2.2.2.2.2.2.1⟩)
    have hl := (drift_bounds' d).1
    have hu := sub_nonneg.mpr (drift_bounds' d).2
    unfold h₅; positivity
  · refine affine_bound μ hj (fun d => ⟨?_,(h d).2.2.2.2.2.2.2⟩)
    have hl := (drift_bounds' d).1
    have hu := sub_nonneg.mpr (drift_bounds' d).2
    unfold h₃; positivity
  · simpa using signed_integral μ hm' (integrable_const (1:ℝ)) (fun _ => zero_le_one)
  · have hf : Integrable f μ := hmi.1
    have h₀ : Integrable (fun d => 1/4-f d) μ := (integrable_const _).sub hf
    have h₁ := signed_integral μ hm' h₀
      (fun d => sub_nonneg.mpr (mean_le ha ha' hu hu' hv (hv'.trans hu') hz d))
    have h₂ : Integrable (fun d => m d * f d) μ := hf.norm.mono'
      (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun d => by
        rw [norm_mul,Real.norm_eq_abs (m d)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hm' d))
    simp only [mul_sub,mul_one_div] at h₁
    rw [integral_sub (hm₀.div_const 4) h₂,integral_div,integral_sub (integrable_const _) hf,
      integral_const,probReal_univ,one_smul] at h₁
    rw [← hmi.2]
    exact h₁

/-- The window-end denominator controls both explicit rules for every
sign kernel q on the given gap law. -/
theorem law_upper {q : Gap → ℝ} (hq : Measurable q)
    (hb : ∀ d, q d ∈ Set.Icc (0:ℝ) 1) :
    let m := fun d => 2*q d-1
    let ω := modulus μ (1/Real.sqrt 6)
    risk μ m (known (mass μ slope)) < knownHi^2*ω^2 ∧
    risk μ m common < commonHi^2*ω^2 := by
  intro m ω
  have ha : 0 < slope := lt_of_lt_of_le (by norm_num [slopeLo]) slope_bounds.1
  have ha' : slope ≤ 1/5 := slope_bounds.2.trans (by norm_num [slopeHi])
  obtain ⟨hl,hu⟩ := mass_bounds μ ha ha'
  have hm : Measurable m := by unfold m;fun_prop
  have hm' (d : Gap) : |m d| ≤ 1 := by
    unfold m; rw [abs_le]; constructor <;> linarith [(hb d).1,(hb d).2]
  have he : ω = 1-slope*mass μ slope := by
    rw [mass_modulus μ ha ha',show (1-slope)/2 = 1/Real.sqrt 6 by unfold slope; ring]
  rw [he]
  have h := upper_bounds slope_bounds.2 hl hu
  exact ⟨(endpoint_law μ ha ha' hm hm' (known_feasible hl)).trans_lt h.1,
    (endpoint_law μ ha ha' hm hm' (common_feasible hu)).trans_lt h.2⟩

end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip sampling tree in word probabilities

The baseline output is one half. Each of the five disjoint scoring
events replaces its loss by the loss at the stated terminal payment.
Probabilities for independent fresh labels multiply.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five
open MeasureTheory
open ThresholdHC.Tier6 (Gap signMean modulus)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

def changeProb (q : Gap → ℝ) (n : ℕ) :=
  wordLaw μ q n n + wordLaw μ q n 0 -
    (wordLaw μ q (n+1) (n+1) + wordLaw μ q (n+1) 0)

def increment (θ z : ℝ) := (1/2+z-θ)^2 - (1/2-θ)^2

def pair (θ z p q : ℝ) := p*increment θ z + q*increment θ (-z)

/-- First no change in five flips. Then a change at 2 followed by
three identical outcomes, a change at 3 followed by two fresh labels,
a change at 4 followed by one fresh label, or changes at 2 on two
successive labels followed by a fresh label. The disagreeing pair of
fresh flips receives the baseline payment. -/
def treeRisk (q : Gap → ℝ) (z : Pay) : ℝ :=
  let θ := signMean μ q
  let p := wordLaw μ q 1 1
  let r := wordLaw μ q 1 0
  (1/2-θ)^2 +
    pair θ z.A (wordLaw μ q 5 5) (wordLaw μ q 5 0) +
    changeProb μ q 1 * pair θ z.B (wordLaw μ q 3 3) (wordLaw μ q 3 0) +
    changeProb μ q 2 * pair θ z.C (p^2) (r^2) +
    changeProb μ q 3 * pair θ z.D p r +
    (changeProb μ q 1)^2 * pair θ z.E p r

private def allProb (q : Gap → ℝ) (n : ℕ) (d : Gap) :=
  q d*(1/2+d.val)^n + (1-q d)*(1/2-d.val)^n

private def H (n : ℕ) (x : ℝ) := ((1+x)/2)^n + ((1-x)/2)^n
private def G (n : ℕ) (x : ℝ) := ((1+x)/2)^n - ((1-x)/2)^n

variable {q : Gap → ℝ} (hq : Measurable q) (hb : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
include hq hb

private theorem allProb_integrable (n : ℕ) : Integrable (allProb q n) μ := by
  refine Integrable.of_mem_Icc 0 1 (by unfold allProb;fun_prop) (ae_of_all _ ?_)
  intro d
  have ha := (hb d).1
  have hc := sub_nonneg.mpr (hb d).2
  have hp : 0 ≤ 1/2+d.val := by linarith [d.property.1]
  have hm : 0 ≤ 1/2-d.val := by linarith [d.property.2]
  unfold allProb
  refine ⟨by positivity,?_⟩
  have hp' := pow_le_one₀ hp (by linarith) (n := n)
  have hm' := pow_le_one₀ hm (by linarith [d.property.1]) (n := n)
  linarith only [mul_le_mul_of_nonneg_left hp' ha,mul_le_mul_of_nonneg_left hm' hc]

private theorem unanimous (n : ℕ) :
    let m := fun d => 2*q d-1
    Integrable (fun d => H n (drift d)) μ ∧
    Integrable (fun d => m d*G n (drift d)) μ ∧
    wordLaw μ q n n + wordLaw μ q n 0 = ∫ d, H n (drift d) ∂μ ∧
    wordLaw μ q n n - wordLaw μ q n 0 = ∫ d, m d*G n (drift d) ∂μ := by
  intro m
  let q' := fun d => 1-q d
  have h₁ := allProb_integrable μ hq hb n
  have h₂ := allProb_integrable μ (q := q') (by unfold q';fun_prop)
    (fun d => ⟨by unfold q';linarith [(hb d).2],by unfold q';linarith [(hb d).1]⟩) n
  have hp : wordLaw μ q n n = ∫ d, allProb q n d ∂μ := by simp [wordLaw,allProb]
  have hm : wordLaw μ q n 0 = ∫ d, allProb q' n d ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    simp only [Nat.sub_zero,pow_zero,one_mul,allProb,q']
    ring
  have hs : (fun d => H n (drift d)) = fun d => allProb q n d + allProb q' n d := by
    ext d
    unfold H drift q' allProb
    rw [show (1+2*d.val)/2=1/2+d.val by ring,show (1-2*d.val)/2=1/2-d.val by ring]
    ring
  have hd : (fun d => m d*G n (drift d)) = fun d => allProb q n d - allProb q' n d := by
    ext d
    unfold G drift q' allProb m
    rw [show (1+2*d.val)/2=1/2+d.val by ring,show (1-2*d.val)/2=1/2-d.val by ring]
    ring
  rw [hp,hm,hs,hd,integral_add h₁ h₂,integral_sub h₁ h₂]
  exact ⟨h₁.add h₂,h₁.sub h₂,rfl,rfl⟩

private theorem change_probability (n k : ℕ) (c : ℝ)
    (he : ∀ x : ℝ, H n x - H (n+1) x = (1-x^k)/c) :
    changeProb μ q n = (1 - ∫ d, drift d^k ∂μ)/c := by
  have h := unanimous μ hq hb n
  have h' := unanimous μ hq hb (n+1)
  have hi : Integrable (fun d => drift d^k) μ := by
    refine Integrable.of_mem_Icc 0 1 (by unfold drift;fun_prop) (ae_of_all _ fun d => ?_)
    have hd : 0 ≤ drift d := by unfold drift;linarith [d.property.1]
    exact ⟨pow_nonneg hd _,pow_le_one₀ hd (by unfold drift;linarith [d.property.2])⟩
  rw [changeProb,h.2.2.1,h'.2.2.1,← integral_sub h.1 h'.1]
  simp_rw [he]
  rw [integral_div,integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]

omit hq hb in
private theorem pair_eq (θ z p r : ℝ) :
    pair θ z p r = (p+r)*z^2 - (2*θ-1)*(p-r)*z := by
  unfold pair increment;ring

private theorem mean_signed (u v : ℝ) (z : Pay) :
    let m := fun d => 2*q d-1
    (∫ d, m d*mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d)) ∂μ) =
      mean z u v (∫ d, m d*drift d ∂μ) (∫ d, m d*g₅ (drift d) ∂μ)
        (∫ d, m d*g₃ (drift d) ∂μ) := by
  intro m
  have he : G 1 = id := by ext x; simp [G];ring
  have hx : Integrable (fun d => m d*drift d) μ := by
    simpa only [he,id_eq] using (unanimous μ hq hb 1).2.1
  have hg : Integrable (fun d => m d*g₅ (drift d)) μ := (unanimous μ hq hb 5).2.1
  have hj : Integrable (fun d => m d*g₃ (drift d)) μ := (unanimous μ hq hb 3).2.1
  have ha := hg.const_mul z.A
  have hb' := hj.const_mul ((1-u)/2*z.B)
  have hc := hx.const_mul ((1-u)/4*z.C)
  have hd := hx.const_mul ((1-v)/8*z.D)
  have he' := hx.const_mul ((1-u)^2/4*z.E)
  have heq (d : Gap) : m d * mean z u v (drift d) (g₅ (drift d)) (g₃ (drift d)) =
      mean z u v (m d*drift d) (m d*g₅ (drift d)) (m d*g₃ (drift d)) := by
    unfold mean;ring
  simp_rw [heq]
  unfold mean
  rw [integral_add (by exact ((ha.add hb').add hc).add hd) he',
    integral_add (by exact (ha.add hb').add hc) hd,integral_add (by exact ha.add hb') hc,
    integral_add ha hb']
  simp only [integral_const_mul]

set_option maxHeartbeats 900000 in
theorem treeRisk_eq (z : Pay) :
    treeRisk μ q z = risk μ (fun d => 2*q d-1) z := by
  let m := fun d => 2*q d-1
  have hq' := Integrable.of_mem_Icc 0 1 hq.aemeasurable (ae_of_all μ hb)
  have hm : (∫ d, m d ∂μ) = 2*signMean μ q-1 := by
    unfold m signMean
    rw [integral_sub (hq'.const_mul 2) (integrable_const _),integral_const_mul,integral_const,
      probReal_univ,one_smul]
  have h₁ := (unanimous μ hq hb 1).2.2
  have h₃' := (unanimous μ hq hb 3).2.2
  have h₅' := (unanimous μ hq hb 5).2.2
  have hs : wordLaw μ q 1 1 + wordLaw μ q 1 0 = 1 := by
    rw [h₁.1,show H 1 = fun _ => 1 by ext x;unfold H;ring,integral_const,probReal_univ,one_smul]
  have hd : wordLaw μ q 1 1 - wordLaw μ q 1 0 = ∫ d, m d*drift d ∂μ := by
    rw [h₁.2,show G 1 = id by ext x;unfold G; simp;ring]
    rfl
  have hp : wordLaw μ q 1 1 ^ 2 + wordLaw μ q 1 0 ^ 2 =
      (1+(∫ d, m d*drift d ∂μ)^2)/2 := by
    rw [←hd]
    linarith only [congrArg (fun x : ℝ => x^2) hs]
  have hn : wordLaw μ q 1 1 ^ 2 - wordLaw μ q 1 0 ^ 2 = ∫ d, m d*drift d ∂μ := by
    rw [sq_sub_sq,hs,one_mul]
    exact hd
  have h₂ := change_probability μ hq hb 1 2 2 (fun x => (reach_identities x).1)
  have hc₃ := change_probability μ hq hb 2 2 4 (fun x => (reach_identities x).2.1)
  have h₄ := change_probability μ hq hb 3 4 8 (fun x => (reach_identities x).2.2)
  change treeRisk μ q z = risk μ m z
  simp only [treeRisk,risk,pair_eq,h₂,hc₃,h₄,hp,hn,hs,hd,h₃'.1,h₃'.2,h₅'.1,h₅'.2,hm]
  rw [mean_signed μ hq hb]
  unfold second mean
  simp only [H,G,h₅,h₃,g₅,g₃,m]
  ring

theorem tree_upper :
    let ω := modulus μ (1/Real.sqrt 6)
    treeRisk μ q (known (mass μ slope)) < knownHi^2*ω^2 ∧
    treeRisk μ q common < commonHi^2*ω^2 := by
  rw [treeRisk_eq μ hq hb,treeRisk_eq μ hq hb]
  exact law_upper μ hq hb

end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip Bayes lower bounds for arbitrary ordered trees

The nearly fair gap δ is positive in the experiment. At δ = 0 the
terminal likelihoods have an exact integer representation. Uniformity
over payments follows by completing a square before taking the limit.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five
open Sparse Filter Topology

def likelihood (t δ : ℝ) (b : Bool) (T : Tape) :=
  (T.map fun w => (1-t)*word (if b then δ else -δ) w +
    t*word (if b then 1/2 else -1/2) w).prod

/-- Average squared error against the all-positive and all-negative laws
with mass t on the deterministic coin and 1-t at gap δ. -/
def loss (t δ : ℝ) : (r : ℕ) → Policy 5 r → Sparse.Pay r → Tape → ℝ
  | 0,_,z,T => (likelihood t δ true T * ((show ℝ from z)-1)^2 +
      likelihood t δ false T * (show ℝ from z)^2)/2
  | r+1,(i,p,q),(x,y),T =>
    (loss t δ r p x (read T i true) + loss t δ r q y (read T i false))/2

namespace Prior

variable (p : Prior)

def valid := p.num < p.den ∧ 0 < p.mixed ∧ 0 < p.scale

def like (δ : ℝ) (b : Bool) (T : Tape) :=
  (p.fair * likelihood 0 δ b T + p.mixed * likelihood (p.num/(p.den:ℝ)) δ b T) / p.scale

def optimum (δ : ℝ) (T : Tape) :=
  let u := p.like δ true T
  let v := p.like δ false T
  u*v/(2*(u+v))

private theorem word_zero (w : List Bool) : word 0 w = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [word,ih]

private theorem word_det (w : List Bool) (b : Bool) :
    word (if b then 1/2 else -1/2) w = if w.all (· == b) then (2:ℝ)^w.length else 0 := by
  induction w with
  | nil => simp [word]
  | cons a w ih =>
    cases a <;> simp only [word,ih,List.all_cons,List.length_cons,pow_succ] <;> cases b <;>
      norm_num <;> split_ifs <;> ring

private theorem factor_pos (hp : p.valid) (b : Bool) (w : List Bool) :
    0 < p.factor b w := by
  exact Nat.add_pos_left (Nat.sub_pos_of_lt hp.1) _

private theorem num_pos (hp : p.valid) (b : Bool) (T : Tape) :
    0 < p.numLike T b := by
  have hh : 0 < (T.map (p.factor b)).prod := by
    induction T with
    | nil => simp
    | cons w T ih => exact Nat.mul_pos (factor_pos p hp b w) ih
  exact Nat.add_pos_right _ (Nat.mul_pos hp.2.1 hh)

private theorem den_pos (hp : p.valid) (T : Tape) : 0 < p.denLike T :=
  Nat.mul_pos hp.2.2 (Nat.pow_pos ((Nat.zero_le _).trans_lt hp.1))

theorem like_zero (hp : p.valid) (b : Bool) (T : Tape) :
    p.like 0 b T = (p.numLike T b : ℝ)/p.denLike T := by
  have hd : 0 < (p.den:ℝ) := by exact_mod_cast (show 0 < p.den from (Nat.zero_le _).trans_lt hp.1)
  have he (w : List Bool) :
      (1-p.num/(p.den:ℝ))*word (if b then 0 else -0) w +
        (p.num/(p.den:ℝ))*word (if b then 1/2 else -1/2) w = (p.factor b w:ℝ)/p.den := by
    simp only [neg_zero,ite_self,word_zero,word_det,factor,Nat.cast_add,Nat.cast_sub hp.1.le,
      Nat.cast_mul,apply_ite Nat.cast,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero]
    split_ifs <;> field_simp
  have h₁ : likelihood (p.num/(p.den:ℝ)) 0 b T =
      ((T.map (p.factor b)).prod : ℝ)/(p.den:ℝ)^T.length := by
    induction T with
    | nil => simp [likelihood]
    | cons w T ih =>
      unfold likelihood at ih ⊢
      rw [List.map_cons,List.prod_cons,he,ih,List.map_cons,List.prod_cons,List.length_cons,
        Nat.cast_mul,pow_succ]
      ring
  have h₀ : likelihood 0 0 b T = 1 := by simp [likelihood,word_zero]
  rw [like,h₀,h₁,numLike,denLike]
  push_cast
  have hs : 0 < (p.scale:ℝ) := by exact_mod_cast hp.2.2
  field_simp

private theorem like_pos (hp : p.valid) (b : Bool) (T : Tape) : 0 < p.like 0 b T := by
  rw [like_zero p hp]
  exact div_pos (by exact_mod_cast num_pos p hp b T) (by exact_mod_cast den_pos p hp T)

private theorem div_nat (u v : ℕ) (hv : 0 < v) : ((u/v:ℕ):ℝ) ≤ (u:ℝ)/v := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self u v

private theorem leaf_le (hp : p.valid) (T : Tape) :
    (p.leaf T : ℝ) / precision ≤ p.optimum 0 T := by
  have hu := p.num_pos hp true T
  have hv := p.num_pos hp false T
  have hd := p.den_pos hp T
  have hs : 0 < precision := by decide
  unfold leaf optimum
  rw [like_zero p hp,like_zero p hp]
  apply le_trans (div_le_div_of_nonneg_right (div_nat _ _ (by positivity)) (by positivity))
  push_cast
  apply le_of_eq
  field_simp

private theorem min_le (f : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : lowerMin f n ≤ f i := by
  induction n with
  | zero => simp [show i=0 by omega,lowerMin]
  | succ n ih =>
    rw [lowerMin]
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst i; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

theorem bellman_le (hp : p.valid) (r : ℕ) (a : Policy 5 r) (T : Tape) :
    (p.bellman r T : ℝ)/precision ≤ Sparse.fair 5 (p.optimum 0) r a T := by
  induction r generalizing T with
  | zero => exact p.leaf_le hp T
  | succ r ih =>
    obtain ⟨i,a,b⟩ := a
    rw [bellman,Sparse.fair]
    let f (j : ℕ) := (p.bellman r (read T j true) + p.bellman r (read T j false))/2
    have hm : lowerMin f T.length ≤ f i := by
      by_cases h : i.val ≤ T.length
      · exact min_le f h
      · have he (j : ℕ) (hj : T.length ≤ j) (c : Bool) : read T j c = [c]::T := by
          simp [Sparse.read,List.getElem?_eq_none hj,List.eraseIdx_of_length_le hj]
        have he' : f i = f T.length := by
          simp only [f,he _ (le_of_not_ge h),he _ le_rfl]
        rw [he']
        exact min_le _ le_rfl
    have hl := Nat.div_mul_le_self
      (p.bellman r (read T i true) + p.bellman r (read T i false)) 2
    have h₁ := Nat.le_trans (Nat.mul_le_mul_right 2 hm) hl
    have h₂ : (lowerMin f T.length:ℝ)*2 ≤ (p.bellman r (read T i true):ℝ) +
        p.bellman r (read T i false) := by exact_mod_cast h₁
    apply le_trans _ (div_le_div_of_nonneg_right
      (add_le_add (ih a (read T i true)) (ih b (read T i false))) (by norm_num : (0:ℝ) ≤ 2))
    rw [←add_div,div_right_comm _ (precision:ℝ)]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr h₂) (by positivity)
private theorem continuous_like (b : Bool) (T : Tape) : Continuous (fun δ => p.like δ b T) := by
  have hw (w : List Bool) : Continuous (fun δ => word δ w) := by
    induction w with
    | nil => simp only [word]; exact continuous_const
    | cons a w ih => cases a <;> simp only [word] <;> fun_prop
  have hl (t : ℝ) : Continuous (fun δ => likelihood t δ b T) := by
    induction T with
    | nil => simp only [likelihood,List.map_nil,List.prod_nil]; exact continuous_const
    | cons w T ih =>
      have hc : Continuous (fun δ => word (if b then δ else -δ) w) := by
        cases b
        · exact (hw w).comp continuous_neg
        · exact hw w
      exact ((continuous_const.mul hc).add continuous_const).mul ih
  exact ((continuous_const.mul (hl 0)).add (continuous_const.mul (hl _))).div_const _

private theorem comparison (hp : p.valid) (r : ℕ) (a : Policy 5 r) (T : Tape) :
    ContinuousAt (fun δ => Sparse.fair 5 (p.optimum δ) r a T) 0 ∧
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ z : Sparse.Pay r,
      Sparse.fair 5 (p.optimum δ) r a T ≤
        (p.fair*loss 0 δ r a z T + p.mixed*loss (p.num/(p.den:ℝ)) δ r a z T)/p.scale := by
  induction r generalizing T with
  | zero =>
    have hu := (p.continuous_like true T).continuousAt (x := 0)
    have hv := (p.continuous_like false T).continuousAt (x := 0)
    have he := add_pos (p.like_pos hp true T) (p.like_pos hp false T)
    constructor
    · exact (hu.mul hv).div (continuousAt_const.mul (hu.add hv))
        (mul_pos (by norm_num : (0:ℝ)<2) he).ne'
    filter_upwards [(hu.add hv).eventually (lt_mem_nhds he)] with δ hd z
    let u := p.like δ true T
    let v := p.like δ false T
    change 0 < u+v at hd
    let y : ℝ := z
    refine le_trans (b := (u*(y-1)^2+v*y^2)/2) ?_ (le_of_eq ?_)
    · change u*v/(2*(u+v)) ≤ _
      rw [div_le_iff₀ (by positivity)]
      linarith only [sq_nonneg ((u+v)*y-u)]
    · unfold u v like y
      simp only [loss]
      ring
  | succ r ih =>
    obtain ⟨i,a,b⟩ := a
    obtain ⟨h₁,h₂⟩ := ih a (read T i true)
    obtain ⟨h₃,h₄⟩ := ih b (read T i false)
    refine ⟨(h₁.add h₃).div_const 2,?_⟩
    filter_upwards [h₂,h₄] with δ h₂' h₄' z
    obtain ⟨x,y⟩ := z
    rw [Sparse.fair,loss,loss]
    exact (div_le_div_of_nonneg_right (add_le_add (h₂' x) (h₄' y))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- First minimize over all terminal payments, then take the lower gap
to zero uniformly over the finite set of ordered sampling policies. -/
theorem bayes_lower (hp : p.valid) {c : ℝ}
    (hc : c < (p.bellman 5 []:ℝ)/precision) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ a : Policy 5 5, ∀ z : Sparse.Pay 5,
      c < (p.fair*loss 0 δ 5 a z [] + p.mixed*loss (p.num/(p.den:ℝ)) δ 5 a z [])/p.scale := by
  let _ := policies 5 5
  apply eventually_all.mpr
  intro a
  obtain ⟨h₁,h₂⟩ := p.comparison hp 5 a []
  have h₃ := h₁.eventually (lt_mem_nhds (hc.trans_le (p.bellman_le hp 5 a [])))
  exact (h₃.and h₂).filter_mono nhdsWithin_le_nhds |>.mono fun δ h z => h.1.trans_le (h.2 z)

end Prior
end ThresholdHC.SharpConstants.Five
end

/-!
# Five-flip lower certificates with positive gaps

At every sufficiently small positive δ the three drift-magnitude laws
in the lower bound have support in {δ,1/2} in gap units. A single
private seed may determine the entire ordered sampling and payment
tree. The risk is averaged over the two homogeneous sign choices.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five
open Filter MeasureTheory Topology
open ThresholdHC.Tier6 (Gap clippedGap modulus)

/-- The strict lower certificates already hold at a rational budget
inside the five-flip window. -/
def budgetWitness : ℝ := 6 - 1/10^21

theorem budget_range : 5 ≤ budgetWitness ∧ budgetWitness < 6 := by
  norm_num [budgetWitness]

def weight (t : ℝ) := 1-(1-2/Real.sqrt budgetWitness)*t

private theorem witness_slope :
    slopeLo ≤ 1 - 2/Real.sqrt budgetWitness ∧ 1 - 2/Real.sqrt budgetWitness ≤ 1 := by
  have hp := Real.sqrt_pos.mpr (by norm_num [budgetWitness] : 0 < budgetWitness)
  have he := Real.sq_sqrt (by norm_num [budgetWitness] : 0 ≤ budgetWitness)
  refine ⟨?_,sub_le_self _ (by positivity)⟩
  rw [le_sub_comm,div_le_iff₀ hp]
  unfold slopeLo budgetWitness at *
  nlinarith

theorem two_point_weight (t : ℝ) {δ : Gap} (h : δ.val ≤ 1/4) :
    (1-t)*clippedGap (1/Real.sqrt budgetWitness) δ +
      t*clippedGap (1/Real.sqrt budgetWitness) ⟨1/2,by norm_num⟩ = weight t := by
  have hp := Real.sqrt_pos.mpr (by norm_num [budgetWitness] : 0 < budgetWitness)
  have he := Real.sq_sqrt (by norm_num [budgetWitness] : 0 ≤ budgetWitness)
  have ha : δ.val ≤ 1/Real.sqrt budgetWitness :=
    h.trans ((le_div_iff₀ hp).mpr (by nlinarith [budget_range.2]))
  have hb : 1/Real.sqrt budgetWitness ≤ 1/2 :=
    (div_le_iff₀ hp).mpr (by nlinarith [budget_range.1])
  rw [clippedGap,clippedGap,min_eq_left ((one_le_div δ.property.1).mpr ha),
    min_eq_right ((div_le_one (by norm_num : (0:ℝ)<1/2)).mpr hb)]
  unfold weight
  norm_num
  ring

def knownFloor : ℝ := 24940797638228864122729/10^23
def commonFloor : ℝ := 25577861081161141930399/10^23

private theorem floor_bounds :
    knownLo^2 * weight witness ^ 2 < knownFloor ∧
    commonLo^2 * (1+mixWeight*weight mixPoint ^ 2) < commonFloor := by
  have h (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : weight t ^ 2 ≤ (1-slopeLo*t)^2 := by
    have hu' := (mul_le_of_le_one_left ht witness_slope.2).trans hu
    exact pow_le_pow_left₀ (sub_nonneg.mpr hu')
      (sub_le_sub_left (mul_le_mul_of_nonneg_right witness_slope.1 ht) _) _
  constructor
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (h witness (by norm_num [witness]) (by norm_num [witness])) (sq_nonneg _))
    norm_num [knownLo,witness,slopeLo,knownFloor]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (h mixPoint (by norm_num [mixPoint]) (by norm_num [mixPoint]))
        (by norm_num [mixWeight] : 0 ≤ mixWeight)) _) (sq_nonneg _))
    norm_num [commonLo,mixWeight,mixPoint,slopeLo,commonFloor]

theorem ordered_lower :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ a : Sparse.Policy 5 5, ∀ z : Sparse.Pay 5,
        knownFloor < loss witness δ 5 a z [] ∧
        commonFloor < loss 0 δ 5 a z [] + mixWeight*loss mixPoint δ 5 a z [] := by
  have hk : knownFloor < (knownPrior.bellman 5 []:ℝ)/precision := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr known_check)
      (by positivity : 0 ≤ (precision:ℝ)))
    norm_num [knownFloor,precision]
  have hc : commonFloor < (commonPrior.bellman 5 []:ℝ)/precision := by
    apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr common_check)
      (by positivity : 0 ≤ (precision:ℝ)))
    norm_num [commonFloor,precision]
  filter_upwards [knownPrior.bayes_lower (by norm_num [Prior.valid,knownPrior,commonPrior]) hk,
    commonPrior.bayes_lower (by norm_num [Prior.valid,knownPrior,commonPrior]) hc,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1/4)] with δ h₁ h₂ hd
  refine ⟨hd.1,hd.2,fun a z => ⟨?_,?_⟩⟩
  · simpa only [knownPrior,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,zero_mul,zero_add,
      one_mul,div_one,witness] using h₁ a z
  · have h := h₂ a z
    simp only [commonPrior,Nat.cast_ofNat,mixPoint,mixWeight] at h ⊢
    linarith only [h]

/-- Every randomized policy misses the lower target on at least one of
the two common-rule laws. The same seed distribution is used for both. -/
theorem randomized_lower {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ (a : Ω → Sparse.Policy 5 5) (z : Ω → Sparse.Pay 5),
      let L := fun t ω => loss t δ 5 (a ω) (z ω) []
      Integrable (L witness) ν → Integrable (L 0) ν → Integrable (L mixPoint) ν →
      knownLo^2 * weight witness ^ 2 < ∫ ω, L witness ω ∂ν ∧
      ∃ t ∈ ({0,mixPoint} : Set ℝ), commonLo^2 * weight t ^ 2 < ∫ ω, L t ω ∂ν := by
  filter_upwards [ordered_lower] with δ hd
  refine ⟨hd.1,hd.2.1,?_⟩
  intro a z L hk h₀ hc
  have hk' := integral_mono (integrable_const knownFloor) hk
    (fun ω => (hd.2.2 (a ω) (z ω)).1.le)
  have hi : Integrable (fun ω => L 0 ω + mixWeight*L mixPoint ω) ν :=
    h₀.add (hc.const_mul _)
  have hc' := integral_mono (integrable_const commonFloor) hi
    (fun ω => (hd.2.2 (a ω) (z ω)).2.le)
  rw [integral_const,probReal_univ,one_smul] at hk' hc'
  rw [integral_add h₀ (hc.const_mul mixWeight),integral_const_mul] at hc'
  refine ⟨floor_bounds.1.trans_le hk',?_⟩
  by_cases h : commonLo^2 < ∫ ω, L 0 ω ∂ν
  · exact ⟨0,by simp,by simpa [weight] using h⟩
  refine ⟨mixPoint,by simp,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ mixWeight by norm_num [mixWeight])
  linarith only [floor_bounds.2,hc',le_of_not_gt h]

/-- The same explicit upper rules throughout the window, with the
common payments independent of both budget and gap law. -/
theorem window_upper (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hq : Measurable q) (hb : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)
    {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) :
    let ω := modulus μ (1/Real.sqrt B)
    treeRisk μ q (known (mass μ slope)) < knownHi^2*ω^2 ∧
    treeRisk μ q common < commonHi^2*ω^2 := by
  intro ω
  have h₀ (x : ℝ) (hx : 0 ≤ x) (d : Gap) : 0 ≤ clippedGap x d :=
    le_min zero_le_one (div_nonneg hx d.property.1.le)
  have hi : Integrable (clippedGap (1/Real.sqrt B)) μ :=
    Integrable.of_mem_Icc 0 1 (by unfold clippedGap;fun_prop)
      (ae_of_all _ fun d => ⟨h₀ _ (by positivity) d,min_le_left _ _⟩)
  have he : modulus μ (1/Real.sqrt 6) ≤ ω := by
    refine integral_mono_of_nonneg (ae_of_all _ (h₀ _ (by positivity))) hi
      (ae_of_all _ fun d => min_le_min le_rfl (div_le_div_of_nonneg_right ?_ d.property.1.le))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hB'.le)
  have hw := pow_le_pow_left₀ (integral_nonneg (h₀ _ (by positivity))) he 2
  obtain ⟨hk,hc⟩ := tree_upper μ hq hb
  exact ⟨hk.trans_le (mul_le_mul_of_nonneg_left hw (sq_nonneg _)),
    hc.trans_le (mul_le_mul_of_nonneg_left hw (sq_nonneg _))⟩

end ThresholdHC.SharpConstants.Five
end
