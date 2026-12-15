import ThresholdHC.Universal.TailBounds
import ThresholdHC.Universal.ReductionTests
import ThresholdHC.Universal.BalanceMoments

/-!
# Both large-gap tests for all sufficiently deep balance caps

This covers the entire region N ≥ 72, N d² ≥ 9, including the endpoint
d = 1/2. All constants are rational.
-/
namespace ThresholdHC.Universal.Reduction
noncomputable section
open Finset Moments Tail

variable {N m : ℕ} {d a : ℝ}

theorem depth_ratio (hm : N = depth m) (hN : 72 ≤ N) :
    16-1/9 ≤ ratio m N ∧ ratio m N ≤ 16+1/9 := by
  have hh : 16*N ≤ m+9 ∧ m+1 ≤ 16*N+7 := by unfold depth at hm; omega
  have h₀ : (72:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h₁ : 16*(N:ℝ) ≤ m+9 := by exact_mod_cast hh.1
  have h₂ : (m:ℝ)+1 ≤ 16*N+7 := by exact_mod_cast hh.2
  rw [ratio, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith

theorem depth_constants (hm : N = depth m) (hN : 72 ≤ N) :
    0 ≤ adjust m N ∧ adjust m N ≤ 0.08 ∧
    0 ≤ basic m N ∧ basic m N ≤ 1.025 ∧ 0 ≤ extra m N ∧ extra m N ≤ 0.078 := by
  obtain ⟨hl,hu⟩ := depth_ratio hm hN
  have h₀ : (72:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h₂ : 0 < ratio m N - 2 := by linarith
  have h₃ : 0 < ratio m N - 3 := by linarith
  have hq : (2:ℝ)/N ≤ 2/72 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h₀
  unfold adjust basic extra
  refine ⟨by linarith, by linarith, by positivity, ?_, by positivity, ?_⟩
  · rw [← le_sub_iff_add_le', div_le_iff₀ h₂]
    linarith
  · rw [div_le_iff₀ h₃]
    linarith

private theorem bonus_bound (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 72 ≤ N)
    (hy : 9 ≤ (N:ℝ)*d^2) (ha : 0 ≤ a) (hu : a ≤ 0.08) :
    d * bonus (2*d) a N ≤ 0.014 := by
  have h₁ := diff_le hd (show 2 ≤ N by omega)
  have h₂ := late_bound hd (by omega : 2 ≤ N) hy
  have h₃ := g_pos (sq_le hd) (N-1)
  have hp := hd.1
  have ht := mul_le_mul_of_nonneg_right
    (show (1/2:ℝ)+2*N*d^2 ≤ 3*(N*d^2) by linarith only [hy]) h₃.le
  calc
    _ = a*(2+a)*(d*N) * (N*(g (2*d) (N-1)-g (2*d) N)) := by unfold bonus; ring
    _ ≤ a*(2+a)*(d*N) * (3*(N*d^2)*g (2*d) (N-1)) :=
      mul_le_mul_of_nonneg_left (h₁.trans ht) (by positivity)
    _ = a*(2+a)*(3*((N*d^2)*(N*d*g (2*d) (N-1)))) := by ring
    _ ≤ 0.08*(2+0.08)*(3*0.027) := by gcongr
    _ ≤ _ := by norm_num

private theorem d_second (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 72 ≤ N)
    (hy : 9 ≤ (N:ℝ)*d^2) (ha : 0 ≤ a) (hu : a ≤ 0.08) :
    0 ≤ d*second N d a ∧ d*second N d a ≤ 0.189 := by
  have hp := hd.1
  constructor
  · rw [second, ← mean_sq]
    exact mul_nonneg hp.le (sum_nonneg fun o _ =>
      mul_nonneg (p_nonneg _ (sq_le hd) _) (sq_nonneg _))
  · have h₀ := (cost_bounds hd (show 0<N by omega)).1
    have h₁ := bonus_bound hd hN hy ha hu
    have h₂ : 0 ≤ d*N*g (2*d) N := mul_nonneg (by positivity) (g_pos (sq_le hd) _).le
    unfold second
    linarith only [h₀,h₁,h₂]

private theorem d_weighted (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hN : 72 ≤ N)
    (hy : 9 ≤ (N:ℝ)*d^2) (ha : 0 ≤ a) (hu : a ≤ 0.08) :
    0 ≤ d*weighted N d a ∧ d*weighted N d a ≤ 0.036 := by
  have hp := hd.1
  have h₀ : (72:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  constructor
  · rw [weighted, ← mean_sq_c]
    exact mul_nonneg hp.le (div_nonneg (sum_nonneg fun o _ =>
      mul_nonneg (p_nonneg _ (sq_le hd) _) (by positivity)) hn.le)
  · have hc := (cost_bounds hd (show 0<N by omega)).1
    have hj : 0 ≤ age (2*d) N := sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (g_pos (sq_le hd) _).le
    have h₁ := mul_le_mul_of_nonneg_left (bonus_bound hd hN hy ha hu) hn.le
    have h₂ := mul_le_mul_of_nonneg_left (age_ratio hd N)
      (show (0:ℝ) ≤ N*d by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hy (mul_nonneg hp.le hj)
    have h₄ := mul_nonneg hn.le hc
    have h₅ : 0 ≤ d*N^2*(4*g (2*d) N + g (2*d) (N-1)) :=
      mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (by norm_num) (g_pos (sq_le hd) _).le) (g_pos (sq_le hd) _).le)
    rw [weighted, ← mul_div_assoc, div_le_iff₀ hn]
    linarith only [h₀,h₁,h₂,h₃,h₄,h₅,hc]

private theorem resolved_width (hm : N = depth m) (hN : 72 ≤ N)
    (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hy : 9 ≤ (N:ℝ)*d^2) :
    (d * width m N d)^2 ≤ 0.5^2 := by
  obtain ⟨ha,hu,h₁,h₂,h₃,h₄⟩ := depth_constants hm hN
  obtain ⟨h₅,h₆⟩ := d_second hd hN hy ha hu
  obtain ⟨h₇,h₈⟩ := d_weighted hd hN hy ha hu
  have hc := (cost_bounds hd (show 0<N by omega)).1
  have hd' : 0 ≤ d*cost (2*d) N := mul_nonneg hd.1.le
    (sum_nonneg fun i _ => (g_pos (sq_le hd) _).le)
  unfold width proxy
  rw [show ∀ x : ℝ, x/0.27 = 100/27*x by intro x; ring]
  apply pow_le_pow_left₀
  · linarith only [hd',mul_nonneg h₁ h₅,mul_nonneg h₃ h₇]
  · linarith only [hc,mul_le_mul h₂ h₆ h₅ (by norm_num),mul_le_mul h₄ h₈ h₇ (by norm_num)]

private theorem resolved_bias (hm : N = depth m) (hN : 72 ≤ N)
    (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hy : 9 ≤ (N:ℝ)*d^2) :
    ((m:ℝ)+1)*d^2*bias N d (adjust m N)^2 ≤ 0.001 := by
  obtain ⟨ha,hu,_⟩ := depth_constants hm hN
  have hc := (cost_bounds hd (show 0<N by omega)).1
  have he := dc_lower hd (by omega : 2 ≤ N) hy
  have hf := late_bound hd (by omega : 2 ≤ N) hy
  let y := (N:ℝ)*d^2
  let b := bias N d (adjust m N)
  have hp : 0 ≤ y := by dsimp [y]; positivity
  have h₀ : 0 ≤ y*(N*d*g (2*d) (N-1)) :=
    mul_nonneg hp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.1.le) (g_pos (sq_le hd) _).le)
  have h₁ : -0.009 ≤ y*b := by
    dsimp [b,bias,y]
    linarith only [mul_nonneg hp hc, mul_le_mul hu hf h₀ (by norm_num)]
  have h₂ : y*b ≤ 0.009 := by
    dsimp [b,bias,y]
    linarith only [he, mul_nonneg ha h₀]
  have h₃ : y*b^2 ≤ 0.000009 := by
    have h₄ : (y*b)^2 ≤ 0.009^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]
    change 9 ≤ y at hy
    linarith only [h₄, mul_le_mul_of_nonneg_right hy (mul_nonneg hp (sq_nonneg b))]
  have hh : (m:ℝ)+1 ≤ 17*N := by
    have := (depth_ratio hm hN).2
    rw [ratio, div_le_iff₀ (by exact_mod_cast (show 0<N by omega))] at this
    linarith [Nat.cast_nonneg (α := ℝ) N]
  change ((m:ℝ)+1)*d^2*b^2 ≤ _
  dsimp only [y] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg d) (sq_nonneg b))]

/-- Both pointwise inequalities (5) in the full large-gap tail. -/
theorem tail_tests (hm : N = depth m) (hN : 72 ≤ N)
    (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hy : 9 ≤ (N:ℝ)*d^2) :
    Tests m N d := by
  have hh : (N:ℝ) ≤ m+1 := by
    have := (depth_ratio hm hN).1
    rw [ratio, le_div_iff₀ (by exact_mod_cast (show 0<N by omega))] at this
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₁ := resolved_width hm hN hd hy
  have h₂ := resolved_bias hm hN hd hy
  have h₃ : ((m:ℝ)+1)*d^2 * loss m N d ≤ 0.5055^2 := by
    rw [loss, mul_add, ← mul_div_assoc, ← mul_div_assoc]
    have he : (((m:ℝ)+1)*d^2*width m N d^2)/(m+1:ℝ) = (d*width m N d)^2 := by
      field_simp
    rw [he]
    linarith only [h₁,h₂]
  refine ⟨le_trans ?_ h₃,h₃⟩
  exact le_mul_of_one_le_left (by unfold loss; positivity)
    (by linarith only [hy,mul_le_mul_of_nonneg_right hh (sq_nonneg d)])

end
end ThresholdHC.Universal.Reduction
