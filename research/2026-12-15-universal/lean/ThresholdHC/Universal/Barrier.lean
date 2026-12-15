import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite likelihood obstruction for repeated balance walks

The inputs are a recursion on two moments of likelihoods under the fair
law and the final likelihood product bound. No restrictions are imposed
on the terminal estimator. All end checks are rational inequalities.

A potential depending on remaining time eliminates the excess cross
moment without solving the inhomogeneous recurrence. A quadratic
supporting inequality eliminates the square root in the Bayes bound.
-/

namespace ThresholdHC.Universal.Barrier

open Finset

/-- The nonnegative excess of the cross moment over the homogeneous
solution is charged against the second moment. The charge decreases
by one increment of Hγ per step. -/
theorem recurrence {m : ℕ} {a H γ : ℝ} (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hm : (m:ℝ) * γ ≤ 1/4)
    (V R : ℕ → ℝ) (hV : V 0 = 0) (hR : R 0 = 1)
    (step : ∀ i < m, ∃ E : ℝ, 0 ≤ E ∧ R (i+1) = (1-γ)*R i + γ*E ∧
        V (i+1) ≤ (1+a*γ)*V i + H*γ*(R i-E/4)) :
    (1+a) * V m ≤ H * ((1+a*γ)^m - (1-γ)^m) := by
  let D (i : ℕ) := R i - (1-γ)^i
  let b (i : ℕ) := (1:ℝ)/4 - i * γ
  have hb (i : ℕ) (hi : i ≤ m) : 0 ≤ b i := by
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ m) hg).trans hm)
  have aux (i : ℕ) (hi : i ≤ m) :
      0 ≤ D i ∧ (1+a)*(V i + H*b i*D i) ≤ H*((1+a*γ)^i - (1-γ)^i) := by
    induction i with
    | zero => simp [D, hV, hR]
    | succ i ih =>
      have him : i < m := hi
      obtain ⟨hd, h⟩ := ih him.le
      obtain ⟨E,he,hr,hv⟩ := step i him
      have hD : D (i+1) = (1-γ)*D i + γ*E := by
        unfold D
        rw [hr, pow_succ]
        ring
      have hD' : D (i+1) ≤ D i + γ*E := by
        rw [hD]
        linarith only [mul_nonneg hd hg]
      have hbi : b (i+1) = b i - γ := by
        unfold b
        push_cast
        ring
      refine ⟨hD.symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hg') hd) (mul_nonneg hg he), ?_⟩
      have hcharge : V (i+1) + H*b (i+1)*D (i+1) ≤
          (1+a*γ)*(V i + H*b i*D i) + H*γ*(1-γ)^i := by
        have h₁ := mul_le_mul_of_nonneg_left hD' (mul_nonneg hH (hb _ hi))
        have h₂ := mul_nonneg (mul_nonneg (mul_nonneg hH hg) he)
          (show 0 ≤ 1/4-b (i+1) by
            unfold b
            exact sub_nonneg.mpr (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hg)))
        have h₃ := mul_nonneg (mul_nonneg ha hg) (mul_nonneg (mul_nonneg hH (hb _ him.le)) hd)
        rw [hbi] at h₁ h₂ ⊢
        have h₄ := congrArg (fun x : ℝ => H*γ*x) (show D i = R i - (1-γ)^i from rfl)
        linarith only [hv, h₁, h₂, h₃, h₄]
      apply (mul_le_mul_of_nonneg_left hcharge (show 0 ≤ 1+a by positivity)).trans
      rw [pow_succ, pow_succ (1-γ)]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1+a*γ by positivity)]
  obtain ⟨hd, h⟩ := aux m le_rfl
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hH (hb _ le_rfl)) hd)) (by positivity)).trans h

/-- A lower exponential comparison uniform over all m ≥ M. -/
theorem exp_lower {m : ℕ} {M t x : ℝ} (ht : 0 < t) (hM : t < M)
    (hm : M ≤ m) (hx : (m:ℝ) * x = t) :
    Real.exp (-(t/(1-t/M))) ≤ (1-x)^m := by
  have hM0 : 0 < M := ht.trans hM
  have hm0 := hM0.trans_le hm
  have h₁ : x ≤ t / M := by
    rw [← hx, mul_comm, mul_div_assoc]
    have hx0 : 0 ≤ x := nonneg_of_mul_nonneg_right (hx.symm ▸ ht.le) hm0
    exact le_mul_of_one_le_right hx0 ((one_le_div hM0).mpr hm)
  have h₂ : t / M < 1 := (div_lt_one hM0).mpr hM
  have h₃ : 0 < 1 - x := sub_pos.mpr (h₁.trans_lt h₂)
  have hr : Real.exp (-(x/(1-x))) ≤ 1-x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have he := Real.add_one_le_exp (x/(1-x))
    have hid : (x/(1-x)+1) * (1-x) = 1 := by field_simp; ring
    linarith only [hid, mul_le_mul_of_nonneg_right he h₃.le]
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hr m)
  rw [← Real.exp_nat_mul, mul_neg, ← mul_div_assoc, hx]
  exact Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left ht.le (sub_pos.mpr h₂) (sub_le_sub_left h₁ 1)))

/-- Certify negative exponentials by taking 256 identical factors.
The convex bound 1+z ≤ exp z handles each factor. -/
private theorem repeated {x : ℝ} (hx : x ≤ 256) :
    (1-x/256)^256 ≤ Real.exp (-x) := by
  have hr : 1-x/256 ≤ Real.exp (-(x/256)) := by
    linarith only [Real.add_one_le_exp (-(x/256))]
  apply (pow_le_pow_left₀ (show 0 ≤ 1-x/256 by linarith) hr 256).trans
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  norm_num
  linarith

private theorem upper_from_repeated {x y : ℝ} (hx : x ≤ 256) (hy : 0 ≤ y)
    (h : 1 ≤ y*(1-x/256)^256) :
    Real.exp x ≤ y := by
  have hh := h.trans (mul_le_mul_of_nonneg_left (repeated hx) hy)
  rw [Real.exp_neg, ← div_eq_mul_inv, one_le_div (Real.exp_pos _)] at hh
  exact hh

/-- Eliminate m from both sides of the comparison using just the threshold M. -/
theorem v_bound {m : ℕ} {a H M γ u v : ℝ}
    (hM : 256 ≤ M) (hm : M ≤ m) (hγ : (m:ℝ) * γ = 4/25)
    (ha : 0 ≤ a) (hH : 0 ≤ H)
    (hu : Real.exp (a*(4/25)) ≤ u)
    (hv : v ≤ Real.exp (-((4/25)/(1-(4/25)/M))))
    (V R : ℕ → ℝ) (hV : V 0 = 0) (hR : R 0 = 1)
    (step : ∀ i < m, ∃ E : ℝ, 0 ≤ E ∧ R (i+1) = (1-γ)*R i + γ*E ∧
        V (i+1) ≤ (1+a*γ)*V i + H*γ*(R i-E/4)) :
    V m ≤ H*(u-v)/(1+a) := by
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hg : 0 ≤ γ := nonneg_of_mul_nonneg_right (by rw [hγ]; norm_num) hm₀
  have hg' : γ ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm₀
    rw [hγ, mul_one]
    linarith
  have hu' : (1+a*γ)^m ≤ u := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 1+a*γ by positivity)
      (show 1+a*γ ≤ Real.exp (a*γ) by rw [add_comm]; exact Real.add_one_le_exp _) m
    rw [← Real.exp_nat_mul, mul_left_comm, hγ] at hh
    exact hh.trans hu
  have hv' := hv.trans (exp_lower (by norm_num) (by linarith) hm hγ)
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (recurrence ha hH hg hg' (by rw [hγ]; norm_num) V R hV hR step).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hu' hv') hH)

theorem product_bound {m : ℕ} {M p q : ℝ} (hM : 256 ≤ M) (hm : M ≤ m)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hmul : (1-16/(m:ℝ))^m ≤ (p*q)^10) :
    Real.exp (-((16/(1-16/M))/10)) ≤ p*q := by
  have hm₀ : 0 < (m:ℝ) := by linarith
  have hx : (m:ℝ) * (16/m) = 16 := by field_simp
  have hr := (exp_lower (by norm_num) (by linarith) hm hx).trans hmul
  by_contra! h
  have hf := pow_lt_pow_left₀ h (mul_nonneg hp hq) (by decide : (10:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, show ((10:ℕ):ℝ)*(-(16/(1-16/M)/10)) = -(16/(1-16/M)) by
    norm_num; ring] at hf
  exact (not_lt.mpr hr) hf

private theorem numeric256 :
    Real.exp ((50*(256/(256-16))/41)*(4/25)) ≤ 1.23148 ∧
    0.85201 ≤ Real.exp (-((4/25)/(1-(4/25)/256))) ∧
    0.18 ≤ Real.exp (-((16/(1-16/256))/10)) := by
  refine ⟨upper_from_repeated (by norm_num) (by norm_num) ?_,
    le_trans ?_ (repeated (by norm_num)), le_trans ?_ (repeated (by norm_num))⟩ <;> norm_num

private theorem numeric4096 :
    Real.exp ((50*(4096/(4096-16))/41)*(4/25)) ≤ 1.21649 ∧
    0.85209 ≤ Real.exp (-((4/25)/(1-(4/25)/4096))) ∧
    0.199 ≤ Real.exp (-((16/(1-16/4096))/10)) := by
  refine ⟨upper_from_repeated (by norm_num) (by norm_num) ?_,
    le_trans ?_ (repeated (by norm_num)), le_trans ?_ (repeated (by norm_num))⟩ <;> norm_num

/-- For t = ((P-Q)/2)^2 and A = (P+Q)/2, the expression t/(3+A)
is at most (D+B*t)/L. Here B/L and D/L are slope and intercept
of the tangent where the supporting square root has value x. -/
private theorem tangent {A t c x : ℝ} (ha : 0 ≤ A) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hx : 0 < x) (h : t ≤ A^2-c) :
    let D := (x^2-c)^2
    let B := x^2+6*x+c
    let L := 2*x*(x+3)^2
    L*t ≤ (3+A)*(D+B*t) := by
  intro D B L
  by_cases hu : L ≤ (3+A)*B
  · have h₁ := mul_le_mul_of_nonneg_right hu ht
    have h₂ : 0 ≤ (3+A)*D := mul_nonneg (by positivity) (sq_nonneg _)
    linarith only [h₁, h₂]
  · have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (not_le.mp hu).le)
    have h₂ : 0 ≤ (A-x)^2*(A*x^2+6*A*x+A*c+3*x^2+2*x*c+3*c) := by positivity
    unfold B L at h₁
    unfold D B L
    linarith only [h₁, h₂]

/-- Pointwise lower bound for arbitrarily chosen output y. -/
theorem pointwise {p q c x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hc : 0 ≤ c)
    (hx : 0 < x) (h : c ≤ p*q) (y : ℝ) :
    let D := (x^2-c)^2
    let B := x^2+6*x+c
    let L := 2*x*(x+3)^2
    L * (3 + (p+q)/2) ≤ 4*L*(((3+p)*(y-1)^2+(3+q)*y^2)/2) + D + B*((p-q)/2)^2 := by
  intro D B L
  let A := (p+q)/2
  let Y := (p-q)/2
  let J := ((3+p)*(y-1)^2+(3+q)*y^2)/2
  have ha : 0 ≤ A := by unfold A; positivity
  have ht : Y^2 ≤ A^2-c := by unfold A Y; linarith only [h]
  have hid : (3+A)*(4*J-(3+A)) = (2*(3+A)*(y-1/2)-Y)^2-Y^2 := by
    unfold J A Y
    ring
  have h₁ : L*Y^2 ≤ (3+A)*(D+B*Y^2) := tangent ha (sq_nonneg _) hc hx ht
  have h₂ := mul_nonneg (show 0 ≤ L by unfold L; positivity) (sq_nonneg (2*(3+A)*(y-1/2)-Y))
  have h₃ := congrArg (fun z : ℝ => L*z) hid
  change L*(3+A) ≤ 4*L*J + D + B*Y^2
  apply le_of_mul_le_mul_left _ (show 0 < 3+A by positivity)
  linarith only [h₁, h₂, h₃]

/-- The fair law has mass weights w and alternatives have densities P,Q.
The alternative signs have prior weights 1/2 and the two fair signs 3/2.
No regularity assumption is needed on the terminal payments. -/
theorem weighted {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (hn : ∑ i ∈ s, w i = 1) (hpn : ∑ i ∈ s, w i * P i = 1)
    (hqn : ∑ i ∈ s, w i * Q i = 1)
    {c x U : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hmul : ∀ i ∈ s, c ≤ P i * Q i)
    (hv : ∑ i ∈ s, w i * ((P i-Q i)/2)^2 ≤ U) (Y : ι → ℝ) :
    let D := (x^2-c)^2
    let B := x^2+6*x+c
    let L := 2*x*(x+3)^2
    (4*L-D-B*U)/(4*L) ≤
      ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  intro D B L
  let j := fun i => w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2
  have hh (i : ι) (hi : i ∈ s) :
      3*L*w i + (L/2)*(w i*P i) + (L/2)*(w i*Q i) ≤
        4*L*j i + D*w i + B*(w i*((P i-Q i)/2)^2) := by
    have hi' : L*(3+(P i+Q i)/2) ≤
        4*L*(((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2) + D + B*((P i-Q i)/2)^2 :=
      pointwise (hp i hi) (hq i hi) hc hx (hmul i hi) (Y i)
    unfold j
    linarith only [mul_le_mul_of_nonneg_left hi' (hw i hi)]
  have hs := sum_le_sum hh
  simp only [sum_add_distrib, ← mul_sum, hn, hpn, hqn] at hs
  rw [div_le_iff₀ (show 0 < 4*L by unfold L; positivity)]
  have hB : 0 ≤ B := by unfold B; positivity
  change 4*L-D-B*U ≤ (∑ i ∈ s, j i) * (4*L)
  linarith only [hs, mul_le_mul_of_nonneg_left hv hB]

/-- Lower bound on the four-experiment risk for m ≥ 256 flips. -/
theorem barrier256 {m : ℕ} (hm : 256 ≤ m) {γ : ℝ} (hγ : (m:ℝ) * γ = 4/25)
    (V R : ℕ → ℝ) (hV : V 0 = 0) (hR : R 0 = 1)
    (hstep : ∀ i < m, ∃ E : ℝ, 0 ≤ E ∧ R (i+1) = (1-γ)*R i + γ*E ∧
        V (i+1) ≤ (1+50*(256/(256-16))/41*γ)*V i + (256/(256-16))*γ*(R i-E/4))
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (hn : ∑ i ∈ s, w i = 1) (hpn : ∑ i ∈ s, w i * P i = 1)
    (hqn : ∑ i ∈ s, w i * Q i = 1)
    (hv : ∑ i ∈ s, w i * ((P i-Q i)/2)^2 = V m)
    (hmul : ∀ i ∈ s, (1-16/(m:ℝ))^m ≤ (P i * Q i)^10) (Y : ι → ℝ) :
    (3+(19/20)^2)*0.5031^2 < ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  obtain ⟨hu,hl,hc⟩ := numeric256
  have hm' : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hh : V m ≤ 0.176 :=
    (v_bound (by norm_num) hm' hγ (by norm_num) (by norm_num) hu hl V R hV hR hstep).trans
      (by norm_num)
  have hc' (i : ι) (hi : i ∈ s) : 0.18 ≤ P i * Q i :=
    hc.trans (product_bound (by norm_num) hm' (hp i hi) (hq i hi) (hmul i hi))
  refine lt_of_lt_of_le ?_ (weighted s w P Q hw hp hq hn hpn hqn (by norm_num)
    (show (0:ℝ) < 0.596 by norm_num) hc' (hv.le.trans hh) Y)
  norm_num

/-- Lower bound on the four-experiment risk for m ≥ 4096 flips. -/
theorem barrier4096 {m : ℕ} (hm : 4096 ≤ m) {γ : ℝ} (hγ : (m:ℝ) * γ = 4/25)
    (V R : ℕ → ℝ) (hV : V 0 = 0) (hR : R 0 = 1)
    (hstep : ∀ i < m, ∃ E : ℝ, 0 ≤ E ∧ R (i+1) = (1-γ)*R i + γ*E ∧
        V (i+1) ≤ (1+50*(4096/(4096-16))/41*γ)*V i + (4096/(4096-16))*γ*(R i-E/4))
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (hn : ∑ i ∈ s, w i = 1) (hpn : ∑ i ∈ s, w i * P i = 1)
    (hqn : ∑ i ∈ s, w i * Q i = 1)
    (hv : ∑ i ∈ s, w i * ((P i-Q i)/2)^2 = V m)
    (hmul : ∀ i ∈ s, (1-16/(m:ℝ))^m ≤ (P i * Q i)^10) (Y : ι → ℝ) :
    (3+(19/20)^2)*0.5033^2 < ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  obtain ⟨hu,hl,hc⟩ := numeric4096
  have hm' : (4096:ℝ) ≤ m := by exact_mod_cast hm
  have hh : V m ≤ 0.1645 :=
    (v_bound (by norm_num) hm' hγ (by norm_num) (by norm_num) hu hl V R hV hR hstep).trans
      (by norm_num)
  have hc' (i : ι) (hi : i ∈ s) : 0.199 ≤ P i * Q i :=
    hc.trans (product_bound (by norm_num) hm' (hp i hi) (hq i hi) (hmul i hi))
  refine lt_of_lt_of_le ?_ (weighted s w P Q hw hp hq hn hpn hqn (by norm_num)
    (show (0:ℝ) < 0.603 by norm_num) hc' (hv.le.trans hh) Y)
  norm_num

end ThresholdHC.Universal.Barrier
