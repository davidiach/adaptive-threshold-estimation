import Mathlib.Algebra.Order.Ring.Pow
import ThresholdHC.SharpConstants.Sparse
import ThresholdHC.SharpConstants.SparseShort
import ThresholdHC.SharpConstants.SparseSignal

/-!
# Achievable risk in the critical hard-cap regime

For any prescribed ordered policy use t times its signed likelihood
component divided by the unsigned mass. A fair reflection of the rule
cancels the odd terms. The cost of the missing probability is charged
at the maximum squared error, four.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private theorem score_square {h A U t P R b y : ℝ} (ha : 1 + |U| ≤ A)
    (ht : t ∈ Icc (0:ℝ) 1) (hy : |y| ≤ 1) (hp : h*(A+b*U) ≤ P) (hr : h*(A+(-b)*U) ≤ R) :
    (P * (t*U/A-y)^2 + R * (t*U/A-(-y))^2)/2 ≤
      h*(A*y^2 + (t^2 - 2*t*b*y)*(U^2/A)) + 4*((P+R)/2-h*A) ∧
    h*A ≤ (P+R)/2 ∧ 0 ≤ U^2/A := by
  have ha' : 0 < A := by linarith [abs_nonneg U]
  let z := t*U/A
  have hz : |z| ≤ 1 := by
    unfold z
    rw [abs_div,abs_of_pos ha',div_le_one ha',abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg U) ht.2).trans (by linarith)
  have he (v : ℝ) (hv : |v| ≤ 1) : (z-v)^2 ≤ 4 := by
    have hh : |z-v| ≤ 2 := (abs_sub _ _).trans (by linarith only [hz,hv])
    nlinarith only [sq_abs (z-v),pow_le_pow_left₀ (abs_nonneg _) hh 2]
  have h₁ := mul_le_mul_of_nonneg_left (he y hy) (sub_nonneg.mpr hp)
  have h₂ := mul_le_mul_of_nonneg_left (he (-y) (by rwa [abs_neg])) (sub_nonneg.mpr hr)
  have heq : (h*(A+b*U)*(z-y)^2+h*(A+(-b)*U)*(z-(-y))^2)/2 =
      h*(A*y^2+(t^2-2*t*b*y)*(U^2/A)) := by
    unfold z
    field_simp
    ring
  refine ⟨?_,by linarith only [hp,hr], by positivity⟩
  rw [← heq]
  change (P*(z-y)^2+R*(z-(-y))^2)/2 ≤ _
  linarith only [h₁,h₂]

private theorem score_bias {e a b M q : ℝ}
    (he : e ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hM : 1 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ e) :
    M * (target e a b)^2 - 2*q*b*target e a b ≤ M - 2*q + e^2 := by
  have hm : 0 < M := by linarith
  have h1 : 0 ≤ M*(1-e) := mul_nonneg hm.le (by linarith [he.2])
  have h2 : 0 ≤ M*e-q := sub_nonneg.mpr (hq'.trans (le_mul_of_one_le_left he.1 hM))
  have hs : |M * target e a b - b*q| ≤ M-q := by
    rw [show M * target e a b - b*q = M*(1-e)*a + (M*e-q)*b by unfold target;ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg h1,abs_mul (M*e-q),abs_of_nonneg h2]
    linarith only [mul_le_of_le_one_right h1 (abs_le.mpr ha),
      mul_le_of_le_one_right h2 (abs_le.mpr hb)]
  have heq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at heq
  have ht := (pow_le_pow_left₀ hq hq' 2).trans (le_mul_of_one_le_left (sq_nonneg e) hM)
  apply le_of_mul_le_mul_left _ hm
  linarith only [heq,ht,sq_nonneg (b*q)]

private theorem score_combine {e a b M h Q t R : ℝ}
    (he : e ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hM : 1 ≤ M) (h₀ : 0 ≤ h) (ht : 0 ≤ t) (hQ : t*Q ≤ e)
    (hr : R ≤ h*(M*(target e a b)^2+(t^2-2*t*b*target e a b)*Q) + 4*(1-h*M) ∧
      h*M ≤ 1 ∧ 0 ≤ Q) :
    h*(2*t-t^2)*Q - e^2 - 4*(1-h*M) ≤ 1-R := by
  have hh : h ≤ 1 := (le_mul_of_one_le_right h₀ hM).trans hr.2.1
  have hu := mul_le_mul_of_nonneg_left
    (score_bias he ha hb hM (mul_nonneg ht hr.2.2) hQ) h₀
  linarith only [hu,hr.1,hr.2.1,mul_le_of_le_one_left (sq_nonneg e) hh]

private theorem score_pay {e t : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1)
    (m : ℕ) (h : ℝ)
    (hd : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, ∀ T : Tape, T.length ≤ m → flips T ≤ m →
      h * (criticalMass e m T + b*criticalSignal e T) ≤ likelihood e a b T)
    (hs : ∀ T : Tape, T.length ≤ m → 1 + |criticalSignal e T| ≤ criticalMass e m T)
    (r : ℕ) (p : Policy m r) (T : Tape) (hl : T.length+r ≤ m) (hf : flips T+r ≤ m) :
    let Q := fair m (fun U => criticalSignal e U ^ 2 / criticalMass e m U) r p T
    let A := fair m (criticalMass e m) r p T
    ∃ z : Pay r, ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
      let L := (likelihood e a b T + likelihood e (-a) (-b) T)/2
      (risk e a b m r p z T + risk e (-a) (-b) m r p z T)/2 ≤
        h*(A*(target e a b)^2 + (t^2-2*t*b*target e a b)*Q) + 4*(L-h*A) ∧
      h*A ≤ L ∧ 0 ≤ Q := by
  induction r generalizing T with
  | zero =>
    refine ⟨t*criticalSignal e T/criticalMass e m T,fun a ha b hb => ?_⟩
    dsimp only
    let z := t*criticalSignal e T/criticalMass e m T
    change (likelihood e a b T*(z-target e a b)^2 +
      likelihood e (-a) (-b) T*(z-target e (-a) (-b))^2)/2 ≤ _ ∧ _ ∧ _
    rw [show target e (-a) (-b) = -target e a b by unfold target;ring]
    exact score_square (hs T hl) ht (target_abs he ha hb) (hd a ha b hb T hl hf)
      (hd (-a) (by constructor <;> linarith [ha.1,ha.2])
        (-b) (by constructor <;> linarith [hb.1,hb.2]) T hl hf)
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    have hlen (s : Bool) : (read T i s).length + r ≤ m := by
      simp only [read,List.length_cons,List.length_eraseIdx]
      split <;> omega
    obtain ⟨x,hx⟩ := ih p (read T i true) (hlen _) (by rw [flips_read];omega)
    obtain ⟨y,hy⟩ := ih q (read T i false) (hlen _) (by rw [flips_read];omega)
    refine ⟨(x,y),fun a ha b hb => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hx a ha b hb
    obtain ⟨h₄,h₅,h₆⟩ := hy a ha b hb
    dsimp only
    rw [risk,risk,fair,fair,← likelihood_split e a b T i,
      ← likelihood_split e (-a) (-b) T i]
    exact ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₅],by linarith only [h₃,h₆]⟩

private theorem critical_attain_of_dominance {e t : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) (p : Policy m m)
    (hd : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, ∀ T : Tape, T.length ≤ m → flips T ≤ m →
      criticalFloor e m * (criticalMass e m T + b*criticalSignal e T) ≤ likelihood e a b T) :
    let h := criticalFloor e m
    let Q := fair m (fun T => criticalSignal e T ^ 2 / criticalMass e m T) m p []
    t*Q ≤ e → h*(2*t-t^2)*Q - e^2 - 4*(1-h*(1+e*m)) ∈ improvements m e := by
  intro h Q hQ
  obtain ⟨z,hz⟩ := score_pay he ht m h hd (fun _ hl => critical_signal_le he.1 hl)
    m p [] (by simp) (by simp [flips])
  have hr := Risks.tree (e := e) p z
  refine ⟨_,hr.average hr.reflect,fun a ha b hb => ?_⟩
  have hp := hz a ha b hb
  have hm : fair m (criticalMass e m) m p [] = 1+e*m := by
    rw [fair_criticalMass]
    simp [criticalMass,H]
  have hl : (likelihood e a b []+likelihood e (-a) (-b) [])/2 = 1 := by
    simp [likelihood]
  dsimp only at hp
  rw [hm,hl] at hp
  exact score_combine he ha hb (le_add_of_nonneg_right (mul_nonneg he.1 (Nat.cast_nonneg _)))
    (criticalFloor_nonneg he _) ht.1 hQ hp

/-- Uniform guaranteed improvement of the reflected score on any
ordered policy at the critical scale. -/
theorem critical_attain {e t : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1) (m : ℕ) (p : Policy m m) :
    let h := criticalFloor e m
    let Q := fair m (fun T => criticalSignal e T ^ 2 / criticalMass e m T) m p []
    t*Q ≤ e → h*(2*t-t^2)*Q - e^2 - 4*(1-h*(1+e*m)) ∈ improvements m e :=
  critical_attain_of_dominance ⟨he.1.le,he.2.le⟩ ht m p (fun _ ha _ hb _ hl hf =>
    critical_dominance ⟨he.1.le,he.2.le⟩ ha hb hl hf)

end ThresholdHC.SharpConstants.Sparse
end

/-! # Optimizing the critical-window loss and controlling the discarded likelihood -/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

def criticalG (v : ℝ) := if v ≤ 1 then v else 2-1/v

theorem critical_optimizer {v : ℝ} (hv : 0 ≤ v) :
    ∃ t ∈ Icc (0:ℝ) 1, t*v ≤ 1 ∧
      (2*t-t^2)*v = criticalG v ∧ 2*(1-t)+t^2*v = criticalG v ∧
      0 ≤ criticalG v ∧ criticalG v ≤ 2 := by
  unfold criticalG
  split_ifs with h
  · exact ⟨1,by norm_num,by simpa,by ring,by ring,hv,by linarith⟩
  · have hp : 1 < v := lt_of_not_ge h
    have hh := one_div_le_one_div_of_le zero_lt_one hp.le
    have hv' : 0 < v := by linarith
    refine ⟨1/v,⟨by positivity,by simpa using hh⟩,by rw [one_div, inv_mul_cancel₀ hv'.ne'],by field_simp,
      by field_simp; ring,by linarith,sub_le_self _ (by positivity)⟩

private theorem criticalG_le {v : ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    criticalG v ≤ 2*(1-t)+t^2*v := by
  unfold criticalG
  split_ifs with h
  · linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1-t^2 by
      nlinarith [ht.1,ht.2]),sq_nonneg (1-t)]
  · have hp : 0 < v := by linarith
    field_simp
    linarith only [sq_nonneg (1-t*v)]

private theorem criticalG_diff {u v : ℝ} (hv : 0 ≤ v) :
    criticalG u - criticalG v ≤ |u-v| := by
  obtain ⟨t,ht,_,_,he,_⟩ := critical_optimizer hv
  have hh : t^2*(u-v) ≤ |u-v| := (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg t)).trans
    (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1 ht.2))
  linarith only [hh,he,criticalG_le (v := u) ht]

theorem criticalG_lipschitz {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |criticalG u-criticalG v| ≤ |u-v| := by
  have hh := criticalG_diff (u := v) hu
  rw [abs_sub_comm v u] at hh
  exact abs_le.mpr ⟨by linarith,criticalG_diff hv⟩

theorem criticalFloor_bounds {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {m : ℕ} (hm : 1 ≤ m) :
    let h := criticalFloor e m
    0 ≤ h ∧ h ≤ 1 ∧ 1-h ≤ 2*e*m ∧ h*(1+e*m) ≤ 1 ∧
    1-h*(1+e*m) ≤ 4*e^2*(m:ℝ)^2 := by
  intro h
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he' : 0 < e := he.1
  have h₀ : 0 ≤ 1-e := by linarith [he.2]
  have h₁ : 2*e^2 ≤ e := by nlinarith [he.2]
  have h₂ : 0 ≤ 1-2*e^2 := by linarith
  have hp : 0 ≤ h := by unfold h criticalFloor; positivity
  have ha := pow_le_one₀ h₂ (sub_le_self _ (by positivity)) (n := m)
  have hb := pow_le_one₀ h₀ (sub_le_self _ he'.le) (n := m)
  have hu : h ≤ 1 := (mul_le_of_le_one_left (by positivity) ha).trans hb
  have hl : 1-e*m-2*e^2*m ≤ h := by
    have ha' := one_add_mul_le_pow (show (-2:ℝ) ≤ -(2*e^2) by linarith) m
    have hb' := one_add_mul_le_pow (show (-2:ℝ) ≤ -e by linarith) m
    rw [← sub_eq_add_neg] at ha' hb'
    unfold h criticalFloor
    linarith only [ha',hb',mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  refine ⟨hp,hu,by linarith only [hl,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) m)],?_,?_⟩
  · have hh : 1+e*m ≤ (1+e)^m := by
      rw [mul_comm e]
      exact one_add_mul_le_pow (by linarith) m
    apply (mul_le_mul_of_nonneg_left hh hp).trans
    unfold h criticalFloor
    rw [mul_assoc, ← mul_pow]
    exact (mul_le_of_le_one_left (by positivity) ha).trans (pow_le_one₀ (by positivity) (by nlinarith))
  · have hh := mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+e*m by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ (m:ℝ)^2 by nlinarith)
      (sq_nonneg e),mul_le_mul_of_nonneg_right h₁ (show 0 ≤ e*(m:ℝ)^2 by positivity)]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Critical-window Bayes lower bound

The prior pairs the sign parameters (1,t) and (−1,−t). At each terminal
history the two lower bounds on the likelihoods give an explicit square
in the real payment. The resulting bound is uniform over payments and
private seed laws. Only a fair-tree bound on the signal remains to supply.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory

private theorem critical_square {h A U t L R : ℝ} (hh : 0 ≤ h) (hA : 0 < A)
    (hl : h*(A+t*U) ≤ L) (hr : h*(A+(-t)*U) ≤ R) (M z : ℝ) :
    h*M^2*(A-t^2*(U^2/A)) ≤ (L*(z-M)^2 + R*(z-(-M))^2)/2 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hr (sq_nonneg _))) (by norm_num : (0:ℝ) ≤ 2))
  rw [show A-t^2*(U^2/A) = (A^2-t^2*U^2)/A by field_simp,
    ← mul_div_assoc, div_le_iff₀ hA]
  linarith only [mul_nonneg hh (sq_nonneg (A*z-M*t*U))]

theorem critical_tree {e t : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) (ht : t ∈ Icc (0:ℝ) 1)
    (m r : ℕ) (p : Policy m r) (z : Pay r) (T : Tape) (hl : T.length+r ≤ m)
    (hf : flips T+r ≤ m) :
    criticalFloor e m * (1-e+e*t)^2 *
      (fair m (criticalMass e m) r p T -
        t^2*fair m (fun U => criticalSignal e U ^ 2 / criticalMass e m U) r p T) ≤
    (risk e 1 t m r p z T + risk e (-1) (-t) m r p z T)/2 := by
  induction r generalizing T with
  | zero =>
    simp only [Nat.add_zero] at hl hf
    have h₀ : 0 < criticalMass e m T :=
      lt_of_lt_of_le (by positivity) (critical_signal_le he.1 hl)
    rw [risk, risk, fair, fair, show target e 1 t = 1-e+e*t by unfold target; ring,
      show target e (-1) (-t) = -(1-e+e*t) by unfold target; ring]
    exact critical_square (criticalFloor_nonneg he m) h₀
      (critical_dominance he (by norm_num)
        ⟨by linarith [ht.1],ht.2⟩ hl hf)
      (critical_dominance he (by norm_num)
        (by constructor <;> linarith [ht.1,ht.2]) hl hf) _ _
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨x,y⟩ := z
    have hlen (b : Bool) : (read T i b).length + r ≤ m := by
      simp only [read, List.length_cons, List.length_eraseIdx]
      split <;> omega
    rw [risk, risk, fair, fair]
    linarith only [ih p x (read T i true) (hlen _) (by rw [flips_read]; omega),
      ih q y (read T i false) (hlen _) (by rw [flips_read]; omega)]

private theorem critical_prior {m : ℕ} {e t B : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ → ℝ} (hf : Risks m e f)
    (hb : ∀ p : Policy m m, ∀ z : Pay m,
      B ≤ (risk e 1 t m m p z [] + risk e (-1) (-t) m m p z [])/2) :
    B ≤ (f 1 t + f (-1) (-t))/2 := by
  induction hf with
  | tree p z => exact hb p z
  | reflect _ ih =>
    simp only [neg_neg]
    linarith only [ih]
  | average _ _ ih₁ ih₂ => linarith only [ih₁,ih₂]
  | @random Ω _ μ _ f _ hi ih =>
    have ha := hi 1 (by norm_num) t ⟨by linarith [ht.1],ht.2⟩
    have hd := hi (-1) (by norm_num) (-t) (by constructor <;> linarith [ht.1,ht.2])
    have h := integral_mono (μ := μ) (integrable_const (2*B)) (ha.add hd)
      (show (fun _ : Ω => 2*B) ≤ (fun ω => f ω 1 t) + (fun ω => f ω (-1) (-t)) from
        fun ω => by simp only [Pi.add_apply]; linarith only [ih ω])
    simp only [Pi.add_apply] at h
    rw [integral_add ha hd, integral_const, probReal_univ, one_smul] at h
    linarith only [h]

/-- Every privately randomized rule satisfies this bound for every tilt t. -/
theorem critical_bayes {m : ℕ} {e t Q g : ℝ} (he : e ∈ Ioc (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1)
    (hQ : ∀ p : Policy m m, fair m (fun T => criticalSignal e T ^ 2 /
      criticalMass e m T) m p [] ≤ Q) (hg : g ∈ improvements m e) :
    g ≤ 1 - criticalFloor e m * (1-e+e*t)^2 * (1+e*m - t^2*Q) := by
  obtain ⟨f,hf,hu⟩ := hg
  have he' : e ∈ Icc (0:ℝ) (1/2) := ⟨he.1.le,he.2⟩
  have hb : criticalFloor e m * (1-e+e*t)^2 * (1+e*m - t^2*Q) ≤
      (f 1 t + f (-1) (-t))/2 := by
    apply critical_prior ht hf
    intro p z
    have h := critical_tree he' ht m m p z [] (by simp) (by simp [flips])
    rw [fair_criticalMass,show criticalMass e m [] = 1+e*m by simp [criticalMass,H]] at h
    exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hQ p) (sq_nonneg t)) _)
      (mul_nonneg (criticalFloor_nonneg he' m) (sq_nonneg _))) h
  linarith only [hb,hu 1 (by norm_num) t ⟨by linarith [ht.1],ht.2⟩,
    hu (-1) (by norm_num) (-t) (by constructor <;> linarith [ht.1,ht.2])]

end ThresholdHC.SharpConstants.Sparse
end

/-! # Finite-sample error in optimizing the critical risk -/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

theorem critical_squeeze {e g v : ℝ} {m : ℕ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (hm : 1 ≤ m) (hv : 0 ≤ v)
    (hu : ∀ t ∈ Icc (0:ℝ) 1,
      g ≤ 1 - criticalFloor e m * (1-e+e*t)^2 * (1+e*m - t^2*(e*v)))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, t*v ≤ 1 →
      criticalFloor e m*(2*t-t^2)*(e*v) - e^2 - 4*(1-criticalFloor e m*(1+e*m)) ≤ g) :
    |g/e - criticalG v| ≤ 21*e*(m:ℝ)^2 := by
  let h := criticalFloor e m
  have he' := he.1
  obtain ⟨hp,hq,hw,_,hr⟩ := criticalFloor_bounds he hm
  obtain ⟨t,ht,htv,ht₁,ht₂,_,hg⟩ := critical_optimizer hv
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₂ : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
  have hd : (1-e+e*t)^2 ≤ 1 := by
    refine pow_le_one₀ ?_ ?_
    · linarith [he.2,mul_nonneg he'.le ht.1]
    · linarith [mul_le_mul_of_nonneg_left ht.2 he'.le]
  rw [abs_le]
  constructor
  · have hb := hl t ht htv
    change h*(2*t-t^2)*(e*v) - e^2 - 4*(1-h*(1+e*m)) ≤ g at hb
    have hc : (1-h)*criticalG v ≤ 4*e*m := by
      linarith only [mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hq),hw]
    rw [le_sub_iff_add_le,le_div_iff₀ he']
    rw [show h*(2*t-t^2)*(e*v) = e*(h*criticalG v) by rw [←ht₁]; ring] at hb
    linarith only [hb,hr,mul_le_mul_of_nonneg_left hc he'.le,
      mul_le_mul_of_nonneg_left hm₂ (sq_nonneg e),mul_le_mul_of_nonneg_left hm' (sq_nonneg e)]
  · have ha : (1-e+e*t)^2*(1-h*(1+e*m)) ≤ 4*e^2*(m:ℝ)^2 :=
      (mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans (mul_le_of_le_one_left (by positivity) hd)
    have hc : h*(1-e+e*t)^2*(t^2*(e*v)) ≤ t^2*(e*v) :=
      mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (sq_nonneg _) hq).trans hd)
    rw [sub_le_iff_le_add,div_le_iff₀ he',←ht₂]
    linarith only [ha,hc,hu t ht,sq_nonneg (e-e*t),
      show 0 ≤ e^2*(m:ℝ)^2 by positivity]

end ThresholdHC.SharpConstants.Sparse
end
