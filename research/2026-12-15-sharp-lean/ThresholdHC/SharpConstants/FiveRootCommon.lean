import ThresholdHC.SharpConstants.FiveRootFixedPoint
import ThresholdHC.SharpConstants.FiveRootAPI

/-!
# Certification of the five-flip nonlinear system

The two equations are the difference of the endpoint risks and its
partial derivative with payments fixed. Precondition them with the
invertible rational matrix [[16587,-9765],[-819,439]]/100. Both center
and secant checks reduce using integer arithmetic in the kernel.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed.Enclosure

abbrev Claim := Packet origin square

def S : Claim := Packet.fixed slope ⟨18350341907227396726*10^6,18350341907227396727*10^6⟩ (by
  obtain ⟨hl,hu⟩ := slope_bounds
  unfold slopeLo at hl
  unfold slopeHi at hu
  norm_num [Box.Holds,scale]
  constructor <;> linarith)

local notation "c" n:max => (Packet.int n : Claim)
local infixl:65 " +ᵉ " => Packet.add
local infixl:65 " -ᵉ " => Packet.sub
local infixl:70 " *ᵉ " => Packet.mul
local infixl:70 " /ᵉ " => Packet.div

def A := c 8 *ᵉ Y *ᵉ X /ᵉ (c 1 +ᵉ Y *ᵉ (c 1 +ᵉ c 15 *ᵉ X))
def B := c 2 *ᵉ Y *ᵉ (c 1 -ᵉ X) *ᵉ X /ᵉ (c 1 +ᵉ Y *ᵉ (c 1 -ᵉ X) *ᵉ (c 1 +ᵉ c 3 *ᵉ X))
def C := Y *ᵉ (c 1 -ᵉ X) *ᵉ X /ᵉ (c 1 +ᵉ Y *ᵉ (c 1 -ᵉ X) *ᵉ (c 1 +ᵉ X.sq))
def D := Y *ᵉ (c 1 -ᵉ X) *ᵉ X /ᵉ (c 2 *ᵉ (c 1 +ᵉ Y *ᵉ (c 1 -ᵉ X)))
def E := Y *ᵉ (c 1 -ᵉ X).sq *ᵉ X /ᵉ (c 2 *ᵉ (c 1 +ᵉ Y *ᵉ (c 1 -ᵉ X).sq))

def risk (t : Claim) :=
  c 1 /ᵉ c 4 -ᵉ (t *ᵉ A -ᵉ (c 1 +ᵉ c 15 *ᵉ t) /ᵉ c 16 *ᵉ A.sq) -ᵉ
  (c 1 -ᵉ t) /ᵉ c 2 *ᵉ (t *ᵉ B -ᵉ (c 1 +ᵉ c 3 *ᵉ t) /ᵉ c 4 *ᵉ B.sq) -ᵉ
  (c 1 -ᵉ t) /ᵉ c 4 *ᵉ (t *ᵉ C -ᵉ (c 1 +ᵉ t.sq) /ᵉ c 2 *ᵉ C.sq) -ᵉ
  (c 1 -ᵉ t) /ᵉ c 8 *ᵉ (t *ᵉ D -ᵉ D.sq) -ᵉ (c 1 -ᵉ t).sq /ᵉ c 4 *ᵉ (t *ᵉ E -ᵉ E.sq)

def derivative :=
  (A -ᵉ c 15 /ᵉ c 16 *ᵉ A.sq).neg +ᵉ
  (X *ᵉ B -ᵉ (c 1 +ᵉ c 3 *ᵉ X) /ᵉ c 4 *ᵉ B.sq) /ᵉ c 2 -ᵉ
  (c 1 -ᵉ X) /ᵉ c 2 *ᵉ (B -ᵉ c 3 /ᵉ c 4 *ᵉ B.sq) +ᵉ
  (X *ᵉ C -ᵉ (c 1 +ᵉ X.sq) /ᵉ c 2 *ᵉ C.sq) /ᵉ c 4 -ᵉ
  (c 1 -ᵉ X) /ᵉ c 4 *ᵉ (C -ᵉ X *ᵉ C.sq) +ᵉ
  (X *ᵉ D -ᵉ D.sq) /ᵉ c 8 -ᵉ (c 1 -ᵉ X) /ᵉ c 8 *ᵉ D +ᵉ
  (c 1 -ᵉ X) /ᵉ c 2 *ᵉ (X *ᵉ E -ᵉ E.sq) -ᵉ (c 1 -ᵉ X).sq /ᵉ c 4 *ᵉ E

def diff := risk X -ᵉ risk (c 0) *ᵉ (c 1 -ᵉ S *ᵉ X).sq
def stationary := derivative +ᵉ c 2 *ᵉ S *ᵉ risk (c 0) *ᵉ (c 1 -ᵉ S *ᵉ X)

def first := X -ᵉ (c 16587 *ᵉ diff -ᵉ c 9765 *ᵉ stationary) /ᵉ c 100
def second := Y -ᵉ (c 439 *ᵉ stationary -ᵉ c 819 *ᵉ diff) /ᵉ c 100

set_option maxHeartbeats 4000000 in
theorem check_first : check first X₀ = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem check_second : check second Y₀ = true := by decide +kernel

end ThresholdHC.SharpConstants.Five.Fixed.Enclosure
end

/-!
# Existence of the five-flip common-rule saddle parameters

The fixed point certifies both equal endpoint losses and stationarity
for the rational payment formulas in FiveRootAPI.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
namespace Enclosure

private theorem eval_int (n : ℤ) (x : Point) :
    (Packet.int n : Claim).f x = (n:ℝ) := rfl
private theorem eval_sub (a b : Claim) (x : Point) :
    (a.sub b).f x = a.f x - b.f x := by rw [sub_eq_add_neg]; rfl
private theorem eval_add (a b : Claim) (x : Point) :
    (a.add b).f x = a.f x + b.f x := rfl
private theorem eval_mul (a b : Claim) (x : Point) :
    (a.mul b).f x = a.f x * b.f x := rfl
private theorem eval_neg (a : Claim) (x : Point) :
    a.neg.f x = -a.f x := rfl
private theorem eval_sq (a : Claim) (x : Point) :
    a.sq.f x = a.f x ^ 2 := by rw [pow_two]; rfl
private theorem eval_div (a b : Claim) (x : Point) :
    (a.div b).f x = a.f x / b.f x := by rw [div_eq_mul_inv]; rfl
private theorem eval_X (x : Point) : X.f x = x.1 := rfl
private theorem eval_Y (x : Point) : Y.f x = x.2 := rfl
private theorem eval_S (x : Point) : S.f x = slope := rfl

attribute [local simp] eval_int eval_sub eval_add eval_mul eval_neg eval_sq
  eval_div eval_X eval_Y eval_S

private theorem eval_risk (t : Claim) (x : Point) :
    (risk t).f x = P (t.f x) (mixturePay x.1 x.2) := by
  simp [risk,A,B,C,D,E,P,mixturePay]

private theorem eval_derivative (x : Point) :
    derivative.f x = paymentDerivative x.1 (mixturePay x.1 x.2) := by
  simp [derivative,A,B,C,D,E,paymentDerivative,mixturePay]

private theorem zeroes : ∃ x ∈ square, diff.f x = 0 ∧ stationary.f x = 0 := by
  obtain ⟨x,hx,e₁,e₂⟩ := fixed_square check_first check_second
  simp only [first,second,eval_X,eval_Y,eval_mul,eval_sub,eval_int,eval_div,Int.cast_ofNat] at e₁ e₂
  exact ⟨x,hx,by linarith only [e₁,e₂],by linarith only [e₁,e₂]⟩

theorem solve : ∃ t b : ℝ, CommonRoot t b := by
  obtain ⟨x,hx,e₁,e₂⟩ := zeroes
  obtain ⟨ht,hb⟩ := mem_square.mp hx
  rw [abs_le] at ht hb
  norm_num [val,X₀,Y₀,scale,radius] at ht hb
  refine ⟨x.1,x.2,⟨by linarith only [ht],by linarith only [ht],by linarith only [hb],
    by linarith only [hb],?_,?_⟩⟩
  · simpa only [diff,eval_sub,eval_risk,eval_X,eval_mul,eval_sq,eval_S,eval_int,
      Int.cast_zero,Int.cast_one,sub_eq_zero] using e₁
  · simpa only [stationary,eval_add,eval_derivative,eval_mul,eval_risk,eval_sub,eval_X,
      eval_S,eval_int,Int.cast_zero,Int.cast_one,Int.cast_ofNat] using e₂

end Enclosure

theorem common_root_exists : ∃ t b : ℝ, CommonRoot t b := Enclosure.solve

end ThresholdHC.SharpConstants.Five.Fixed
end

/-!
# Lifting endpoint certificates to the whole five-flip game

A bound at the limiting denominator applies to all budgets in [5,6).
For the known law the payments may depend on the induced endpoint mass.
For the common rule one payment vector must work throughout [0,1].
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed
open MeasureTheory Set
open ThresholdHC.Tier6 (Gap clippedGap modulus)

theorem full_window {k : ℝ} (hk : 0 ≤ k) (p : ℝ → Pay)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Feasible (p t) t ∧ P t (p t) ≤ k*(1-slope*t)^2)
    {B : ℝ} (hB : 5 ≤ B) (hB' : B < 6) (μ : Measure Gap) [IsProbabilityMeasure μ] :
    (deterministic (p (mass μ slope))).covers μ B k := by
  apply deterministic_covers
  intro q hq hb
  have ha : 0 < slope := lt_of_lt_of_le (by norm_num [slopeLo]) slope_bounds.1
  have ha' : slope ≤ 1/5 := slope_bounds.2.trans (by norm_num [slopeHi])
  obtain ⟨hz,hc⟩ := hp (mass μ slope) (mass_bounds μ ha ha')
  have hm : Measurable (fun d => 2*q d-1) := by fun_prop
  have hm' (d : Gap) : |2*q d-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hb d).1,(hb d).2]
  rw [mass_modulus μ ha ha',show (1-slope)/2 = 1/Real.sqrt 6 by unfold slope; ring] at hc
  rw [treeRisk_eq μ hq hb]
  apply (endpoint_law μ ha ha' hm hm' hz).trans
  apply hc.trans
  have h₀ (x : ℝ) (hx : 0 ≤ x) (d : Gap) : 0 ≤ clippedGap x d :=
    le_min zero_le_one (div_nonneg hx d.property.1.le)
  have hi : Integrable (clippedGap (1/Real.sqrt B)) μ :=
    Integrable.of_mem_Icc 0 1 (by unfold clippedGap;fun_prop)
      (ae_of_all _ fun d => ⟨h₀ _ (by positivity) d,min_le_left _ _⟩)
  have he : modulus μ (1/Real.sqrt 6) ≤ modulus μ (1/Real.sqrt B) := by
    refine integral_mono_of_nonneg (ae_of_all _ (h₀ _ (by positivity))) hi
      (ae_of_all _ fun d => min_le_min le_rfl (div_le_div_of_nonneg_right ?_ d.property.1.le))
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hB'.le)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (h₀ _ (by positivity))) he 2) hk

private theorem window_sup {k : ℝ} (hk : 0 ≤ k) (f : ℝ → ℝ)
    (hf : ∀ B ∈ Ico (5:ℝ) 6, f B ≤ k) :
    Real.sqrt (sSup (f '' Ico (5:ℝ) 6)) ^ 2 ≤ k := by
  have h : sSup (f '' Ico (5:ℝ) 6) ≤ k := by
    refine csSup_le ⟨f budgetWitness, budgetWitness, budget_range, rfl⟩ ?_
    rintro _ ⟨B,hB,rfl⟩
    exact hf B hB
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt h) 2).trans_eq (Real.sq_sqrt hk)

theorem K_upper {k : ℝ} (hk : 0 ≤ k) (p : ℝ → Pay)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Feasible (p t) t ∧ P t (p t) ≤ k*(1-slope*t)^2) :
    K^2 ≤ k := by
  apply window_sup hk knownSq
  intro B hB
  have h : k ∈ knownBounds B := by
    refine ⟨hk,fun μ hμ => ⟨deterministic (p (mass μ slope)),?_⟩⟩
    let _ := hμ
    exact full_window hk p hp hB.1 hB.2 μ
  exact csInf_le ⟨0,fun _ e => e.1⟩ h

theorem U_upper {k : ℝ} (hk : 0 ≤ k) (z : Pay)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, Feasible z t ∧ P t z ≤ k*(1-slope*t)^2) :
    U^2 ≤ k := by
  apply window_sup hk commonSq
  intro B hB
  have h : k ∈ commonBounds B := by
    refine ⟨hk,deterministic z,fun μ hμ => ?_⟩
    let _ := hμ
    exact full_window hk (fun _ => z) hp hB.1 hB.2 μ
  exact csInf_le ⟨0,fun _ e => e.1⟩ h

end ThresholdHC.SharpConstants.Five.Fixed
end
