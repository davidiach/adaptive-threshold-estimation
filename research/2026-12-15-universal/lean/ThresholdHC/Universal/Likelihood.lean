import ThresholdHC.Universal.LikelihoodStep
import ThresholdHC.Universal.Survival
import ThresholdHC.Universal.Barrier

/-!
# Four-experiment risk on a finite likelihood process

The only structural condition on adjacent marginals is `BalanceStep`.
The mixture histories can vary at each time. The terminal choice of
estimate is unrestricted, and terminal atoms can include private random
choices and all intermediate observations.
-/
noncomputable section
namespace ThresholdHC.Universal.Likelihood
open Finset

theorem second_of_survival {r H : ℝ} (hr : r^2 < 1) (hH : 1 ≤ H*(1-r^2)) :
    Second r H := by
  intro n
  let S := ∑ k ∈ range (n+1), (n.choose k:ℝ)^2 * word r n k ^ 2
  let T := ∑ k ∈ range (n+1), (n.choose k:ℝ)^2
  have h : (1-r^2)*S ≤ T := (survival_bounds n hr).2
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hh : S ≤ T * H := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
    linarith only [h, mul_le_mul_of_nonneg_left hH hT]
  calc
    _ = (S - T*H)/4^n := by
      unfold S T mass
      simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (by positivity)

theorem normalized {m : ℕ} {r : ℝ} {μ : ℕ → Law}
    (h0 : ∀ f, μ 0 f = f 1 1) (hs : ∀ i < m, BalanceStep r (μ i) (μ (i+1)))
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hterm : ∀ f, μ m f = ∑ i ∈ s, w i * f (P i) (Q i)) :
    (∑ i ∈ s, w i = 1) ∧ (∑ i ∈ s, w i * P i = 1) ∧ (∑ i ∈ s, w i * Q i = 1) := by
  have h (k : ℕ) (hk : k ≤ m) : μ k (fun _ _ => 1) = 1 ∧
      μ k (fun x _ => x) = 1 ∧ μ k (fun _ y => y) = 1 := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      obtain ⟨ha,hb,hc⟩ := (hs k hk).normalized
      rw [ha,hb,hc]
      exact ih (by omega)
  simpa only [hterm, mul_one] using h m le_rfl

private theorem scale_bound {m : ℕ} {r M : ℝ}
    (hr : (m:ℝ)*r^2 = 16) (hM : 16 < M) (hm : M ≤ m) :
    r^2 < 1 ∧ 1 ≤ (M/(M-16))*(1-r^2) := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (m:ℝ))
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith only [hr, mul_le_mul_of_nonneg_right hm (sq_nonneg r)]

/-- The weighted risk lower bound for at least 256 flips. -/
theorem risk256 {m : ℕ} (hm : 256 ≤ m) (r : ℝ) (hr : (m:ℝ)*r^2 = 16)
    (μ : ℕ → Law) (h0 : ∀ f, μ 0 f = f 1 1)
    (hs : ∀ i < m, BalanceStep r (μ i) (μ (i+1)))
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (hterm : ∀ f, μ m f = ∑ i ∈ s, w i * f (P i) (Q i))
    (hmul : ∀ i ∈ s, (1-16/(m:ℝ))^m ≤ (P i * Q i)^10) (Y : ι → ℝ) :
    (3+(19/20)^2)*0.5031^2 < ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  obtain ⟨hr', hH⟩ := scale_bound hr (by norm_num) (show (256:ℝ) ≤ m by exact_mod_cast hm)
  obtain ⟨hn,hpn,hqn⟩ := normalized h0 hs s w P Q hterm
  exact Barrier.barrier256 hm (γ := scale r) (by unfold scale; linarith)
    (fun i => μ i center) (fun i => μ i cross)
    (by rw [h0]; norm_num [center]) (by rw [h0]; norm_num [cross])
    (fun i hi => (hs i hi).moments hr' (by norm_num) (by norm_num)
      (second_of_survival hr' hH)) s w P Q hw hp hq hn hpn hqn (hterm center).symm hmul Y

/-- The weighted risk lower bound for at least 4096 flips. -/
theorem risk4096 {m : ℕ} (hm : 4096 ≤ m) (r : ℝ) (hr : (m:ℝ)*r^2 = 16)
    (μ : ℕ → Law) (h0 : ∀ f, μ 0 f = f 1 1)
    (hs : ∀ i < m, BalanceStep r (μ i) (μ (i+1)))
    {ι : Type*} (s : Finset ι) (w P Q : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, 0 ≤ P i) (hq : ∀ i ∈ s, 0 ≤ Q i)
    (hterm : ∀ f, μ m f = ∑ i ∈ s, w i * f (P i) (Q i))
    (hmul : ∀ i ∈ s, (1-16/(m:ℝ))^m ≤ (P i * Q i)^10) (Y : ι → ℝ) :
    (3+(19/20)^2)*0.5033^2 < ∑ i ∈ s, w i * ((3+P i)*(Y i-1)^2+(3+Q i)*(Y i)^2)/2 := by
  obtain ⟨hr', hH⟩ := scale_bound hr (by norm_num) (show (4096:ℝ) ≤ m by exact_mod_cast hm)
  obtain ⟨hn,hpn,hqn⟩ := normalized h0 hs s w P Q hterm
  exact Barrier.barrier4096 hm (γ := scale r) (by unfold scale; linarith)
    (fun i => μ i center) (fun i => μ i cross)
    (by rw [h0]; norm_num [center]) (by rw [h0]; norm_num [cross])
    (fun i hi => (hs i hi).moments hr' (by norm_num) (by norm_num)
      (second_of_survival hr' hH)) s w P Q hw hp hq hn hpn hqn (hterm center).symm hmul Y

end ThresholdHC.Universal.Likelihood
