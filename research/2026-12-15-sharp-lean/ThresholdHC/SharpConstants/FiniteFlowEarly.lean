import ThresholdHC.SharpConstants.FiniteFlowSound

/-! Translate integer upper bounds into the signed short residual coefficients. -/
noncomputable section
namespace ThresholdHC.SharpConstants.FlowCheck
open Residual

variable {w : ℕ → ℕ}

theorem Sound.outflow (h : Sound w) {n : ℕ} (hn : n < 1024) :
    let s := edge w n
    heatArrival n (s+1) - heatMass (n+1) (s+1) =
      (min (left n s) (debt n s) : ℕ) / (2*(den n s:ℝ)) ∧
    heatMass (n+1) (s+1) < heatArrival n (s+1) := by
  let s := edge w n
  obtain ⟨hl,hr⟩ := h.straddle hn
  have hs : s ≤ n := (h.row hn).1
  have hw : heatRaw n s = (left n s:ℝ) / den n s := by
    rw [← weight_left _ _ hs, heatMass, max_eq_right hl.le]
  have hv : -heatRaw n (s+2) = (debt n s:ℝ) / den n s := by
    rw [← weight_debt _ _ hs, max_eq_right (neg_nonneg.mpr hr.le)]
  have he : heatArrival n (s+1) = heatRaw n s / 2 := by
    change (max 0 (heatRaw n s) + max 0 (heatRaw n (s+2))) / 2 = _
    rw [max_eq_right hl.le, max_eq_left hr.le, add_zero]
  have hd : (0:ℝ) < den n s := by exact_mod_cast den_pos n s
  change heatArrival n (s+1) - heatMass (n+1) (s+1) = _ ∧ _
  have eq : heatArrival n (s+1) - heatMass (n+1) (s+1) =
      min (heatRaw n s) (-heatRaw n (s+2)) / 2 := by
    rw [he, heatMass, heatRaw_parents]
    rcases le_total (heatRaw n s) (-heatRaw n (s+2)) with ha|ha
    · rw [min_eq_left ha, max_eq_left (by linarith), sub_zero]
    · rw [min_eq_right ha, max_eq_right (by linarith)]
      ring
  refine ⟨?_, sub_pos.mp (eq.symm ▸ (show 0 < min (heatRaw n s) (-heatRaw n (s+2)) / 2 from
    div_pos (lt_min hl (neg_pos.mpr hr)) (by norm_num)))⟩
  rw [eq, hw, hv, Nat.cast_min]
  rcases le_total (left n s:ℝ) (debt n s:ℝ) with ha|ha
  · rw [min_eq_left ha, min_eq_left (div_le_div_of_nonneg_right ha hd.le)]
    ring
  · rw [min_eq_right ha, min_eq_right (div_le_div_of_nonneg_right ha hd.le)]
    ring

private theorem early_algebra {e d v S R n s a b : ℝ} (hd : 0 < d) (he : 0 ≤ e)
    (hs : 0 < S) (hv : 0 ≤ v) (hl : v ≤ S*R) (hu : S*R ≤ v+n)
    (ha : e*10^18*(125*(v+n)^2-44*(n+1)*S^2) ≤ 1000*d*S^2*a)
    (hb : e*10^18*(127*(s+1)*S-300*v) ≤ 1250*d*S*b) :
    e/(2*d)*(R^2/4-(11/125)*(n+1)) ≤ a/10^18 ∧
    e/(2*d)*((72/625+11/125)*(s+1)-(12/25)*R) ≤ b/10^18 := by
  constructor
  · have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hv.trans hl) hu 2) he
    field_simp
    apply le_of_mul_le_mul_right _ (pow_pos hs 2)
    linarith only [ha,hx]
  · have hx := mul_le_mul_of_nonneg_left hl he
    field_simp
    apply le_of_mul_le_mul_right _ hs
    linarith only [hb,hx]

set_option Elab.async false

private theorem early_integer {e d v n s k : ℕ} {a b : ℤ} {R : ℝ} (hd : 0 < d) (hk : 0 < k)
    (hl : (v:ℝ) ≤ k*R) (hu : k*R ≤ (v:ℝ)+n)
    (ha : (e:ℤ)*10^18*(125*((v:ℤ)+n)^2-44*((n:ℤ)+1)*k^2) ≤ 1000*(d:ℤ)*k^2*a)
    (hb : (e:ℤ)*10^18*(127*((s:ℤ)+1)*k-300*(v:ℤ)) ≤ 1250*(d:ℤ)*k*b) :
    (e:ℝ)/(2*d)*(R^2/4-(11/125)*((n:ℝ)+1)) ≤ (a:ℝ)/10^18 ∧
    (e:ℝ)/(2*d)*((72/625+11/125)*((s:ℝ)+1)-(12/25)*R) ≤ (b:ℝ)/10^18 := by
  have ha' := (Int.cast_le (R := ℝ)).mpr ha
  have hb' := (Int.cast_le (R := ℝ)).mpr hb
  push_cast at ha' hb'
  rw [← show (10:ℝ)^18 = 1000000000000000000 by norm_num] at ha' hb'
  exact early_algebra (v := (v:ℝ)) (by exact_mod_cast hd) (by positivity)
    (by exact_mod_cast hk) (Nat.cast_nonneg _) hl hu ha' hb'

theorem Sound.early (h : Sound w) (n : ℕ) (hn : n < 400) : EarlyBounds n := by
  have hN : n < 1024 := by omega
  have H := h n hN
  simp only [test, Bool.and_eq_true, ite_eq_left hn] at H
  have HH := H.1.2
  simp only [shortTest, Bool.and_eq_true, decide_eq_true_eq] at HH
  obtain ⟨⟨he,ha⟩,hb⟩ := HH
  change (rows n).1 = edge w n at he
  unfold EarlyBounds
  dsimp only
  rw [he]
  refine ⟨(h.row hN).1,(h.row hN).2.1,fun j hj hp hx => h.exit hN hj hp hx,?_⟩
  have hw := (h.outflow hN).1
  have hx := (h.outflow hN).2
  rw [hw, heatScore_exit n _ (h.row hN).1 hx]
  have hm : 0 < heatMass n (edge w n) := (h.straddle hN).1.trans_le (le_max_right _ _)
  have hl := h.score hN (h.row hN).1 (h.row hN).2.1 hm
  exact early_integer (e := min (left n (edge w n)) (debt n (edge w n)))
    (d := den n (edge w n)) (v := z w n (edge w n)) (n := n) (s := edge w n)
    (a := (rows n).2.1) (b := (rows n).2.2) (R := heatScore n (edge w n))
    (k := scale) (den_pos _ _) (by norm_num [scale]) hl.1 hl.2 ha hb

end ThresholdHC.SharpConstants.FlowCheck
