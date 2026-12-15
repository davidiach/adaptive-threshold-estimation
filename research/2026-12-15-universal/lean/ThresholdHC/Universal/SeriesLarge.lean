import ThresholdHC.Universal.SeriesConnect
import ThresholdHC.Universal.SeriesWallis

/-!
# Large balance caps reduced to one compact rectangle

The tail with N d² ≥ 9 is unconditional. The remaining scaled region
uses just the comparisons on finite-degree sums stated in Rectangle.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset Reduction

variable {N m : ℕ} {d : ℝ}

theorem rectangle_tests (checks : Rectangle) (hm : N = depth m) (hN : 72 ≤ N)
    (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hy : (N:ℝ)*d^2 ≤ 9) :
    Tests m N d := by
  let t := 1/(N:ℝ)
  let u := Real.sqrt N*d
  let z := Real.sqrt N*g 0 N
  let k := ratio m N
  let w := width m N d / Real.sqrt N
  let b := bias N d (adjust m N)
  have hn : 0 < N := by omega
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hk : k ∈ Set.Icc (16-1/9:ℝ) (16+1/9) := depth_ratio hm hN
  have hk₀ : 0 < k := by linarith [hk.1]
  have hw : 0 ≤ w := div_nonneg (width_bounds hm hN hd).1 (Real.sqrt_nonneg _)
  have hy' : (N:ℝ)*d^2 ∈ Set.Icc (0:ℝ) 9 := ⟨by positivity,hy⟩
  have hz : z ∈ Set.Icc (0.56418*(1-t/6)) 0.5642 := wallis hN
  have ht : t ∈ Set.Icc (0:ℝ) (1/72) :=
    ⟨by unfold t; positivity, div_le_div_of_nonneg_left zero_le_one
      (by norm_num) (by exact_mod_cast hN)⟩
  have he : u^2 = (N:ℝ)*d^2 := by unfold u; rw [mul_pow,Real.sq_sqrt hn'.le]
  have hu : u ∈ Set.Icc (0:ℝ) 3 :=
    ⟨mul_nonneg (Real.sqrt_nonneg _) hd.1.le, le_of_sq_le_sq
      (by rw [he]; norm_num; exact hy) (by norm_num)⟩
  have hH : 0 ≤ ∑ j ∈ range 36, Hterm t (u^2) j := by
    rw [he]
    exact (scaled_H_nonneg hn hd).trans (H_cut hN hy').2
  have hw' : w ≤ truncatedWidth t u k z := width_le hm hN hd hy'
  have hx : Safe u k b w := by
    obtain ⟨hl, hh⟩ := bias_bounds hm hN hd hy'
    rcases le_total b 0 with hb | hb
    · have h₁ : truncatedBias t u k z 35 ≤ b := hl
      have hh' := interpolate checks ht hu hk hz hH hw hw' (Or.inl rfl)
      exact hh'.reduce hk₀ (by nlinarith only [hb,h₁]) hw le_rfl
    · have h₁ : b ≤ truncatedBias t u k z 36 := hh
      have hh' := interpolate checks ht hu hk hz hH hw hw' (Or.inr rfl)
      exact hh'.reduce hk₀ (pow_le_pow_left₀ hb h₁ _) hw le_rfl
  have h₁ : b^2/4 + w^2/k = loss m N d := by
    unfold b w k loss ratio
    rw [div_pow, Real.sq_sqrt hn'.le]
    congr 1
    field_simp
  have h₂ : k*u^2 = ((m:ℝ)+1)*d^2 := by
    rw [he]
    unfold k ratio
    field_simp
  have hh := hx.test hk₀
  rw [h₁, h₂] at hh
  exact hh

/-- Sufficient large-depth premise independent of m, N and the gap law. -/
theorem large_tests (checks : Rectangle) (hm : N = depth m) (hN : 72 ≤ N)
    (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) : Tests m N d := by
  rcases le_total ((N:ℝ)*d^2) 9 with hy|hy
  · exact rectangle_tests checks hm hN hd hy
  · exact tail_tests hm hN hd hy

end ThresholdHC.Universal.Series
end
