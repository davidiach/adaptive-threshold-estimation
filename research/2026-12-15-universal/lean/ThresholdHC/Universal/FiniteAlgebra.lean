import ThresholdHC.Universal.ReductionTests
import ThresholdHC.Universal.FiniteDefs

/-!
# Clearing the finite-cap denominators

The integer margin test represents twice the gap by Z/D.
The five common-scale inputs represent one, mean work, the age sum
and the two survival probabilities. This proof converts its two
nonnegative margins to the two inequalities of AGE (5).
-/

noncomputable section
namespace ThresholdHC.Universal.Finite
open Moments Reduction

private theorem scale_width {n L R T D X : ℝ} (hT : T = D * L) (hX : n = X * R)
    (c h v w : ℝ) :
    5832000000 * L * R * (h*c) +
      5000 * (T * R * (16000000*h*v) + L * (16000000*n*h*w)) =
    (43200000000 * L * R) * h * proxy 0.27 c (D*v + X*w) := by
  rw [hT,hX]
  unfold proxy
  norm_num
  ring

private theorem scaled_tests {P S D h Z d F W f w : ℝ}
    (hP : 0 < P) (hS : 0 < S) (hD : 0 < D) (hh : 0 < h)
    (hd : Z = 2*d*D) (hF : F = 4000*D*h*f) (hW : W = S*h*w)
    (h1 : 0 ≤ 4 * P * (1011 * (2*S*D*h))^2 -
      (P * (S*F)^2 + 4*(4000*D*W)^2))
    (h2 : 0 ≤ 16 * D^2 * (1011 * (2*S*D*h))^2 -
      Z^2 * (P * (S*F)^2 + 4*(4000*D*W)^2)) :
    f^2/4 + w^2/P ≤ 0.5055^2 ∧ P*d^2*(f^2/4 + w^2/P) ≤ 0.5055^2 := by
  let Q := (4000*S*D*h)^2
  have hQ : 0 < Q := by unfold Q; positivity
  have hE : (1011 * (2*S*D*h))^2 = Q * 0.5055^2 := by
    unfold Q
    norm_num
    ring
  have hY : P * (S*F)^2 + 4*(4000*D*W)^2 = 4*P*Q*(f^2/4+w^2/P) := by
    rw [hF,hW]
    unfold Q
    field_simp
  rw [hE,hY] at h1 h2
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4*P*Q by positivity)
    rw [mul_assoc (4*P) Q (0.5055^2)]
    exact sub_nonneg.mp h1
  · apply le_of_mul_le_mul_left _ (show 0 < 16*D^2*Q by positivity)
    calc
      _ = Z^2 * (4*P*Q*(f^2/4+w^2/P)) := by rw [hd]; ring
      _ ≤ 16 * D^2 * (Q * 0.5055^2) := sub_nonneg.mp h2
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem margins_sound {m N : ℕ} (hN : 0 < N) (hm : 14*N ≤ m+1)
    {D Z h d : ℝ} (hd : Z = 2*d*D) (hD : 0 < D) (hh : 0 < h)
    (h1 : 0 ≤ (margins (fun i : ℕ => (i:ℝ)) m N D Z h (h*cost (2*d) N)
      (h*age (2*d) N) (h*g (2*d) N) (h*g (2*d) (N-1))).1)
    (h2 : 0 ≤ (margins (fun i : ℕ => (i:ℝ)) m N D Z h (h*cost (2*d) N)
      (h*age (2*d) N) (h*g (2*d) N) (h*g (2*d) (N-1))).2) :
    Reduction.Tests m N d := by
  let P := (m:ℝ) + 1
  let n := (N:ℝ)
  let a := 120 * P - 1855 * n
  let R := P - 3*n
  let L := 3000 * (P - 2*n)
  let T := L + 1009*n + 2000
  let S := 43200000000 * L * R
  let A := a * (2000*n + a) * (h*g (2*d) (N-1) - h*g (2*d) N)
  let V := 1000000 * (3*(h*cost (2*d) N) - 4*n*(h*g (2*d) N)) + A
  let U := 1000000 * (4*(h*cost (2*d) N) + 9*(h*age (2*d) N) -
    n*n * (4*(h*g (2*d) N) + h*g (2*d) (N-1))) + n*A
  let W := 5832000000 * L * R * (h*cost (2*d) N) + 5000 * (T*R*V + L*U)
  let F := 4000 * D*h - Z * (2000*(h*cost (2*d) N) + a*(h*g (2*d) (N-1)))
  have hn : 0 < n := by unfold n; exact_mod_cast hN
  have hP : 0 < P := by unfold P; positivity
  have hm' : 14*n ≤ P := by unfold n P; exact_mod_cast hm
  have hR : 0 < R := by unfold R; linarith
  have hL : 0 < L := by unfold L; linarith
  have hS : 0 < S := by unfold S; positivity
  have hk : 14 ≤ ratio m N := (le_div_iff₀ hn).mpr hm'
  have ha : a = 1000*n*adjust m N := by
    change 120*P-1855*n = 1000*n*(0.065+0.12*(P/n-16))
    norm_num
    field_simp
    ring
  have hT : T = basic m N * L := by
    have nz : ratio m N - 2 ≠ 0 := by linarith
    have e : L = 3000*n*(ratio m N-2) := by
      change 3000*(P-2*n) = 3000*n*(P/n-2)
      field_simp
    change L + 1009*n + 2000 = (1+(((1+2/n)/3+0.003)/(ratio m N-2)))*L
    rw [e]
    norm_num
    field_simp
    ring
  have hX : n = extra m N * R := by
    have nz : ratio m N - 3 ≠ 0 := by linarith
    have e : R = n*(ratio m N-3) := by
      change P-3*n = n*(P/n-3)
      field_simp
    rw [e]
    unfold extra
    field_simp
  have hA : A = 1000000*h*bonus (2*d) (adjust m N) N := by
    unfold A
    rw [ha]
    unfold n bonus
    ring
  have hV : V = 16000000*h*second N d (adjust m N) := by
    unfold V
    rw [hA]
    unfold n second
    ring
  have hU : U = 16000000*n*h*weighted N d (adjust m N) := by
    unfold U
    rw [hA]
    have hn' : 0 < (N:ℝ) := hn
    unfold n weighted
    field_simp
    ring
  have hW : W = S*h*width m N d := by
    unfold W
    rw [hV,hU]
    exact scale_width hT hX _ _ _ _
  have hF : F = 4000*D*h*bias N d (adjust m N) := by
    unfold F
    rw [hd, ha]
    unfold n bias
    ring
  apply scaled_tests hP hS hD hh hd hF hW
  · simp only [margins, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1
    simp only [pow_two]
    exact h1
  · simp only [margins, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h2
    simp only [pow_two]
    exact h2

end ThresholdHC.Universal.Finite
end
