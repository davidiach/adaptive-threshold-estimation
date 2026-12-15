import ThresholdHC.SharpConstants.HeatStrip
import ThresholdHC.SharpConstants.HeatProduct

/-!
# An effective polynomial barrier criterion for the heat rule

The two score polynomials are tested on a compact box. These tests are
independent of the gap law, the depth and the stochastic model. Positive
parts are retained in the test to cover the one-parent transition.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.HeatStrip
open Real MeasureTheory
open ThresholdHC.Tier6 (Gap)

def upper (y : ℝ) := (802000 - 439695*y + 393436*y^2 - 274461*y^3 +
    173857*y^4 - 73177*y^5 + 15043*y^6)/1000000

def lower (y : ℝ) := (794000 - 449653*y + 401000*y^2 - 274845*y^3 +
    155975*y^4 - 52355*y^5 + 7446*y^6)/1000000

def lift (F : ℝ → ℝ) (n s : ℕ) := √(n+1:ℝ) * F (s / √(n+1:ℝ))

def shift (y t r p : ℝ) := r^2*(1-y^2*p) + t*y*(1+(1-y^2)*p)

/-- Multiplication by a positive power of r clears all denominators. -/
def test (F : ℝ → ℝ) (y t r p : ℝ) :=
  max 0 (shift y t r p) * (F y - r*F ((y-t)/r)) +
    max 0 (shift y (-t) r p) * (F y - r*F ((y+t)/r))

def rectangle : Prop :=
  ∀ y t r p : ℝ, 0 ≤ y → y ≤ 1.31 → 0 < t → t ≤ 1/32 →
    0 < r → r^2+t^2 = 1 → 0 ≤ p → y^2*p ≤ 1 → low t y ≤ p → p ≤ high t y →
    test lower y t r p ≤ 0 ∧ 0 ≤ test upper y t r p

def base : Prop :=
  ∀ s ≤ 1023, s % 2 = 1023 % 2 → 0 < heatMass 1023 s →
    lift lower 1023 s ≤ heatScore 1023 s ∧ heatScore 1023 s ≤ lift upper 1023 s

theorem tie (n : ℕ) (hn : 1023 ≤ n) (hp : 0 = n % 2) :
    lift lower n 0 ≤ heatReset n ∧ heatReset n ≤ lift upper n 0 := by
  obtain ⟨hl,hu⟩ := heatReset_sq_bounds n hp
  have ha : (0.794:ℝ)^2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have hb : (2:ℝ)/π ≤ 0.638 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have hnn : (1023:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := (heatReset_bounds n).1
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
  have ht := Real.sqrt_nonneg (n+1:ℝ)
  rw [lift,lift,Nat.cast_zero,zero_div,show lower 0 = 0.794 by norm_num [lower],
    show upper 0 = 0.802 by norm_num [upper]]
  constructor
  · have hh := (mul_le_mul_of_nonneg_left ha (show 0 ≤ (n+1:ℝ) by positivity)).trans hl
    nlinarith
  · have hh := hu.trans (mul_le_mul_of_nonneg_left hb (show 0 ≤ (n+2:ℝ) by positivity))
    nlinarith

private theorem weight {n s : ℕ} {y t r p : ℝ} (ht : ((n:ℝ)+2)*t^2 = 1)
    (hr : r^2=(n+1:ℝ)*t^2) (hy : y=(s+1:ℝ)*t)
    (hp : heatQ (n+2) (s+1) = t*y*p) :
    max 0 (shift y t r p) = (n+1:ℝ)*heatMass n s ∧
    max 0 (shift y (-t) r p) = (n+1:ℝ)*heatMass n (s+2) := by
  have hh : heatRaw (n+1) (s+1) = t^2*(1-y^2*p) := by
    rw [heatRaw,show n+1+1=n+2 from rfl,hp,Nat.cast_succ,Nat.cast_succ,
      show (n:ℝ)+1+1=n+2 by ring,div_eq_iff (by positivity)]
    rw [mul_comm _ ((n:ℝ)+2), ←mul_assoc ((n:ℝ)+2) (t^2),ht,hy]
    ring
  have hD := heatRaw_difference n s
  rw [hp,hh] at hD
  have hA := heatRaw_parents n s
  rw [hh] at hA
  have hp₀ : (0:ℝ) ≤ n+1 := by positivity
  have hm := congrArg (fun x : ℝ => ((n:ℝ)+1)*x) hA
  have e : y*t=(s+1:ℝ)*t^2 := by rw [hy]; ring
  have hw : (s+1:ℝ)*(t^2*(1-y^2*p))+t*y*p = t*y*(1+(1-y^2)*p) := by
    rw [←mul_assoc,←e]; ring
  rw [hw] at hD
  simp only [heatMass,mul_max_of_nonneg _ _ hp₀,mul_zero]
  change ((n:ℝ)+1)*(t^2*(1-y^2*p)) = _ at hm
  constructor <;> congr 1 <;> rw [shift,hr] <;> linarith only [hm,hD]

theorem step (h : rectangle) (n : ℕ) (hn : 1023 ≤ n) (s : ℕ) (hs : s ≤ n)
    (_ : s % 2 = n % 2) (hp : 0 < heatMass (n+1) (s+1)) :
    heatArrival n (s+1) * lift lower (n+1) (s+1) ≤
      (heatMass n s * lift lower n s + heatMass n (s+2) * lift lower n (s+2))/2 ∧
    (heatMass n s * lift upper n s + heatMass n (s+2) * lift upper n (s+2))/2 ≤
      heatArrival n (s+1) * lift upper (n+1) (s+1) := by
  let M := √((n:ℝ)+2)
  let t := M⁻¹
  let r := √((n:ℝ)+1) * t
  let y := (s+1:ℝ)*t
  let p := heatQ (n+2) (s+1)/(t*y)
  have hm : 0 < M := by unfold M; positivity
  have ht : 0 < t := by unfold t; positivity
  have hy : 0 < y := by unfold y; positivity
  have hr : 0 < r := by unfold r; positivity
  have he : M*t=1 := mul_inv_cancel₀ hm.ne'
  have ht' := scale (show 1024 ≤ n+2 by omega)
  push_cast at ht'
  have ht₂ : (n+2:ℝ)*t^2=1 := ht'.2.2.1
  have hu : r^2=(n+1:ℝ)*t^2 := by unfold r; rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hw : y ≤ 1.31 := by
    by_contra! hh
    have hu := heat_outer (n:=n+1) (s:=s+1) (by omega) (by omega)
    rw [Nat.cast_succ,Nat.cast_succ, show (n:ℝ)+1+1=n+2 by ring,div_eq_mul_inv] at hu
    exact (ne_of_gt hp) (max_eq_left (hu hh.le).le)
  have hq := q_bounds (s:=s+1) (show 1024 ≤ n+2 by omega) (by omega) ht
    (by push_cast; exact ht₂) (by rw [Nat.cast_succ]; exact hw.trans (by norm_num))
  rw [Nat.cast_succ] at hq
  have hpy : heatQ (n+2) (s+1) = t*y*p := (mul_div_cancel₀ _ (mul_pos ht hy).ne').symm
  have hp₀ : 0 ≤ p := div_nonneg (heatQ_nonneg _ _ (by omega)) (mul_pos ht hy).le
  have hp₁ : y^2*p ≤ 1 := by
    have hh : 0 < heatRaw (n+1) (s+1) := lt_of_not_ge (fun hu =>
      ne_of_gt hp (max_eq_left hu))
    rw [heatRaw,div_pos_iff_of_pos_right (by positivity),sub_pos,
      show n+1+1=n+2 from rfl,hpy,Nat.cast_succ] at hh
    unfold y at hh ⊢
    linarith only [hh]
  obtain ⟨hl,hu'⟩ := h y t r p hy.le hw ht ht'.2.1 hr (by linarith only [hu,ht₂])
    hp₀ hp₁ ((le_div_iff₀ (mul_pos ht hy)).mpr ((mul_comm _ _).trans_le hq.1))
    ((div_le_iff₀ (mul_pos ht hy)).mpr (hq.2.trans_eq (mul_comm _ _)))
  obtain ⟨ha,hb⟩ := weight (n:=n) (s:=s) ht₂ hu rfl hpy
  have heq (F : ℝ → ℝ) :
      2*(n+1:ℝ) * heatResidual (lift F) n s = M * test F y t r p := by
    have h₀ : lift F (n+1) (s+1) = M*F y := by
      rw [lift,Nat.cast_succ,Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring,div_eq_mul_inv]
    have h₁ : lift F n s = M*(r*F ((y-t)/r)) := by
      have hy₁ : (y-t)/r=(s:ℝ)/√(n+1:ℝ) := by
        unfold y r
        field_simp
        ring
      rw [hy₁,←mul_assoc, lift,show M*r=√(n+1:ℝ) by unfold r; rw [mul_left_comm,he,mul_one]]
    have h₂ : lift F n (s+2) = M*(r*F ((y+t)/r)) := by
      have hy₂ : (y+t)/r=((s:ℝ)+2)/√(n+1:ℝ) := by
        unfold y r
        field_simp
        ring
      rw [hy₂,←mul_assoc,lift,Nat.cast_add,Nat.cast_ofNat,
        show M*r=√(n+1:ℝ) by unfold r; rw [mul_left_comm,he,mul_one]]
    rw [test,ha,hb,heatResidual,h₀,h₁,h₂,
      show heatArrival n (s+1)=(heatMass n s + heatMass n (s+2))/2 from rfl]
    ring
  have hpos : (0:ℝ)<2*(n+1) := by positivity
  constructor
  · apply sub_nonpos.mp
    change heatResidual (lift lower) n s ≤ 0
    exact nonpos_of_mul_nonpos_right ((heq _).trans_le (mul_nonpos_of_nonneg_of_nonpos hm.le hl)) hpos
  · apply sub_nonneg.mp
    change 0 ≤ heatResidual (lift upper) n s
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hm.le hu').trans_eq (heq _).symm) hpos

theorem edge {y : ℝ} (h : 1.23 ≤ y) (h' : y ≤ 1.31) :
    0.569 ≤ lower y ∧ upper y ≤ 0.590 := by
  let a := y-1.23
  let b := 1.31-y
  have ha : 0 ≤ a := sub_nonneg.mpr h
  have hb : 0 ≤ b := sub_nonneg.mpr h'
  constructor
  · rw [←sub_nonneg]
    convert (show 0 ≤ (1272265458669897*b^6 + 6712453234980854*a*b^5 +
      14747263451601095*a^2*b^4 + 17304094570765620*a^3*b^3 +
      11469314247894855*a^4*b^2 + 4086729421085174*a^5*b +
      614435044627913*a^6) / 131072000000 by positivity) using 1
    unfold a b lower
    ring
  · rw [←sub_nonneg]
    convert (show 0 ≤ (319828510673473*b^6 + 2462778311504886*a*b^5 +
      6789493924337855*a^2*b^4 + 8909518096830580*a^3*b^3 +
      5819275739691695*a^4*b^2 + 1672928397533366*a^5*b +
      116622687733617*a^6) / 262144000000 by positivity) using 1
    unfold a b upper
    ring

/-- All exits after row 1023, conditional on the two explicit barrier tests. -/
theorem late_exit (hr : rectangle) (hb : base) (n : ℕ) (hn : 1023 ≤ n) : heatSharpExit n := by
  intro i hi hpar hp
  cases i with
  | zero => rw [heatArrival_zero] at hp; exact (lt_irrefl _ hp).elim
  | succ s =>
    have hs : s ≤ n := by omega
    obtain ⟨hl,hu⟩ := heatExit_parents n s hs hp
    have hm : 32 ≤ √(n+1:ℝ) := by
      have hh : (1023:ℝ) ≤ n := by exact_mod_cast hn
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hpos : 0 < √(n+1:ℝ) := by positivity
    have h₁ : 1.30 < ((s+2:ℕ):ℝ)/√(n+1:ℝ) :=
      lt_of_not_ge (fun h => (not_lt_of_ge hu.le) (heat_inner hn (by omega) h))
    have h₂ : (s:ℝ)/√(n+1:ℝ) ≤ 1.31 :=
      le_of_not_gt (fun h => (not_lt_of_ge hl.le) (heat_outer hn (by omega) h.le))
    have h₃ : 1.23 ≤ (s:ℝ)/√(n+1:ℝ) := by
      rw [lt_div_iff₀ hpos] at h₁
      push_cast at h₁
      rw [le_div_iff₀ hpos]
      linarith
    obtain ⟨h₄,h₅⟩ := edge h₃ h₂
    have hmass : 0 < heatMass n s := hl.trans_le (le_max_right _ _)
    obtain ⟨h₆,h₇⟩ := heatScore_comparison (lift lower) (lift upper) 1023 hb tie
      (step hr) n hn s hs (by omega) hmass
    have hlo := (mul_le_mul_of_nonneg_left h₄ hpos.le).trans h₆
    have hhi := h₇.trans (mul_le_mul_of_nonneg_left h₅ hpos.le)
    rw [heatScore_exit n s hs hp,Nat.cast_succ]
    constructor
    · have h := pow_le_pow_left₀ (heatScore_bounds n s).1 hhi 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at h
      linarith only [h,Nat.cast_nonneg (α:=ℝ) n]
    · rw [div_le_iff₀ hpos] at h₂
      linarith only [h₂,hm,hlo]

theorem product (hr : rectangle) (hb : base)
    (hx : ∀ n : ℕ, 400 ≤ n → n < 1023 → heatSharpExit n)
    (he : ∀ x : ℝ, 0 < x → x ≤ 1 → ∑ n ∈ Finset.range 400, heatSharpResidual x n ≤ 0)
    (μ : Measure Gap) [IsProbabilityMeasure μ] (hi : Integrable (fun d : Gap => d.val⁻¹) μ) :
    (∫ d : Gap, heatWork (2*d.val) ∂μ) * (∫ d : Gap, heatSecond (2*d.val) ∂μ) ≤
      (∫ d : Gap, d.val⁻¹ ∂μ)^2 / 8 := by
  have tail (n : ℕ) (hn : 400 ≤ n) : heatSharpExit n :=
    if h : n < 1023 then hx n hn h else late_exit hr hb n (by omega)
  apply heatSharp_product μ hi
  refine ae_of_all _ fun d => ?_
  have h₀ : 0 < 2*d.val := by linarith [d.property.1]
  have h₁ : 2*d.val ≤ 1 := by linarith [d.property.2]
  exact heatSharp_from_cutoff h₀ h₁ tail (he _ h₀ h₁)

end ThresholdHC.SharpConstants.HeatStrip
end
