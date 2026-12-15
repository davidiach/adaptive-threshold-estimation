import ThresholdHC.Universal.SeriesInterpolate
import ThresholdHC.Universal.SeriesTruncate
import ThresholdHC.Universal.SeriesScale
import ThresholdHC.Universal.Tail

/-!
# Connecting the finite alternating bounds to one balance call

The constants D₁ and R may be rounded up because both conditional
moments are nonnegative, even when the formulas for those moments
contain terms of opposite signs. The bias is bounded on both sides.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset Reduction Moments

def scaled (N : ℕ) (d : ℝ) (term : ℝ → ℝ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N/2+1), term (1/(N:ℝ)) ((N:ℝ)*d^2) j

def upperWidth (m N : ℕ) (d : ℝ) :=
  proxy 0.27 (cost (2*d) N) (1.025*second N d (adjust m N) +
    0.078*weighted N d (adjust m N))

variable {m N : ℕ} {d : ℝ}

theorem scaled_H_nonneg (hN : 0 < N) (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) :
    0 ≤ scaled N d Hterm := by
  apply nonneg_of_mul_nonneg_right _ (g_pos (r := 0) (by norm_num) N)
  rw [scaled, ← H_sum hN d]
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  let n := N-1
  have he : N = n+1 := by unfold n; omega
  have hr := Tail.sq_le hd
  calc
    g (2*d) N = g (2*d) (n+1) := by rw [he]
    _ ≤ g (2*d) n := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+2 by positivity)
      linarith only [g_ratio hr n, g_pos hr n]

theorem width_bounds (hm : N = depth m) (hN : 72 ≤ N) (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) :
    0 ≤ width m N d ∧ width m N d ≤ upperWidth m N d := by
  obtain ⟨_,_,hd₀,hd₁,hr₀,hr₁⟩ := depth_constants hm hN
  have hc : 0 ≤ cost (2*d) N := sum_nonneg fun _ _ => (g_pos (Tail.sq_le hd) _).le
  have hv : 0 ≤ second N d (adjust m N) := by
    rw [second, ← mean_sq]
    exact sum_nonneg fun i _ => mul_nonneg (p_nonneg N (Tail.sq_le hd) i) (sq_nonneg _)
  have hw : 0 ≤ weighted N d (adjust m N) := by
    rw [weighted, ← mean_sq_c]
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (p_nonneg N (Tail.sq_le hd) i)
      (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
  unfold width upperWidth proxy
  constructor
  · positivity
  · exact div_le_div_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hd₁ hv) (mul_le_mul_of_nonneg_right hr₁ hw))
        (by norm_num))) (by norm_num)

theorem bias_eq (m : ℕ) (hp : 0 < N) (d : ℝ) :
    bias N d (adjust m N) =
      signed (Real.sqrt N*d) (ratio m N) (Real.sqrt N*g 0 N) (scaled N d Cterm)
        (scaled N d Fterm) := by
  unfold bias signed scaled
  rw [C_sum hp d, F_sum hp d,
    show Real.sqrt N*d*(Real.sqrt N*g 0 N) = N*d*g 0 N by
      rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring]
  change 1-d*(_ + adjust m N*N*_/2) =
    1-_*(_ + adjust m N*_/2)
  ring

set_option maxHeartbeats 800000 in
theorem upper_eq (m : ℕ) (hp : 0 < N) (d : ℝ) :
    upperWidth m N d / Real.sqrt N =
      Real.sqrt N*g 0 N * spread (1/N) (ratio m N)
        (scaled N d Cterm) (scaled N d Jterm) (scaled N d Gterm)
        (scaled N d Fterm) (scaled N d Hterm) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hp
  have hb (a : ℝ) :
      bonus (2*d) a N = a*(2+a)*N*(g 0 N * scaled N d Hterm) := by
    rw [scaled, ← H_sum hp d]
    unfold bonus
    ring
  rw [div_eq_iff (Real.sqrt_pos.mpr hn).ne', mul_right_comm, mul_right_comm (Real.sqrt N),
    ← sq, Real.sq_sqrt hn.le]
  unfold upperWidth proxy second weighted spread
  rw [hb, C_sum hp d, J_sum hp d, G_sum hp d, F_sum hp d]
  unfold scaled adjust correction
  field_simp
  ring

private theorem spread_mono {t k C J G F H C' J' G' F' H' : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ correction k)
    (hc : C ≤ C') (hj : J ≤ J') (hg : G' ≤ G) (hf : F' ≤ F) (hh : H ≤ H') :
    spread t k C J G F H ≤ spread t k C' J' G' F' H' := by
  unfold spread
  exact add_le_add (sub_le_sub (sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left hc (by positivity))
    (mul_le_mul_of_nonneg_left hj (by positivity)))
    (mul_le_mul_of_nonneg_left hg (by positivity)))
    (mul_le_mul_of_nonneg_left hf (by positivity)))
    (mul_le_mul_of_nonneg_left hh (by positivity))

theorem width_le (hm : N = depth m) (hN : 72 ≤ N) (hd : d ∈ Set.Ioc (0:ℝ) (1/2))
    (hy : (N:ℝ)*d^2 ∈ Set.Icc (0:ℝ) 9) :
    width m N d / Real.sqrt N ≤
      truncatedWidth (1/N) (Real.sqrt N*d) (ratio m N) (Real.sqrt N*g 0 N) := by
  have hp : 0 < N := by omega
  have hh := (width_bounds hm hN hd).2
  apply (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)).trans
  rw [upper_eq m hp d, truncatedWidth, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _)
    (g_pos (r := 0) (by norm_num) _).le)
  exact spread_mono (by positivity) (depth_constants hm hN).1
    (C_cut hN hy).2 (J_cut hN hy).2 (G_cut hN hy).1 (F_cut hN hy).1 (H_cut hN hy).2

private theorem signed_anti {u k h C C' F F' : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (ha : 0 ≤ correction k) (hc : C ≤ C') (hf : F ≤ F') :
    signed u k h C' F' ≤ signed u k h C F := by
  unfold signed
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu hh)
  linarith only [hc, mul_le_mul_of_nonneg_left hf ha]

theorem bias_bounds (hm : N = depth m) (hN : 72 ≤ N) (hd : d ∈ Set.Ioc (0:ℝ) (1/2))
    (hy : (N:ℝ)*d^2 ∈ Set.Icc (0:ℝ) 9) :
    truncatedBias (1/N) (Real.sqrt N*d) (ratio m N) (Real.sqrt N*g 0 N) 35 ≤
      bias N d (adjust m N) ∧
    bias N d (adjust m N) ≤
      truncatedBias (1/N) (Real.sqrt N*d) (ratio m N) (Real.sqrt N*g 0 N) 36 := by
  have hp : 0 < N := by omega
  have hh := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (g_pos (r := 0) (by norm_num) N).le
  have hu := mul_nonneg (Real.sqrt_nonneg (N:ℝ)) hd.1.le
  have ha : 0 ≤ correction (ratio m N) := (depth_constants hm hN).1
  simp only [bias_eq m hp d, truncatedBias, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨signed_anti hu hh ha (C_cut hN hy).2 (F_cut hN hy).2,
         signed_anti hu hh ha (C_cut hN hy).1 (F_cut hN hy).1⟩

end ThresholdHC.Universal.Series
end
