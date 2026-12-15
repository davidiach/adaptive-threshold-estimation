import ThresholdHC.Universal.TailCost

/-!
# Large-gap estimates uniform in the depth

Estimate the survival probability by combining the fair ratio with a
geometric decrease at each step. The cost and age estimates require
only finite recurrences.
-/
namespace ThresholdHC.Universal.Tail
noncomputable section
open Finset Moments
variable {d : ℝ} {N : ℕ}

private theorem half (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (n : ℕ) :
    g (2*d) n ≤ 2*g (2*d) (n+1) := by
  induction n with
  | zero => norm_num [g_zero,g_one]
  | succ n ih => linarith only [g_test (sq_le hd) n (1/2),ih]

theorem age_ratio (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (N : ℕ) :
    2*d^2 * age (2*d) N ≤ cost (2*d) N := by
  have he (n : ℕ) :
      2*d^2 * (age (2*d) n + cost (2*d) n) =
        cost (2*d) n + g (2*d) n - 2*(n+1:ℝ)*g (2*d) (n+1) := by
    induction n with
    | zero => norm_num [age,cost,g_zero,g_one]
    | succ n ih =>
      unfold age cost at *
      rw [sum_range_succ,sum_range_succ]
      push_cast
      linear_combination ih + 2 * g_two_step (2*d) n
  have hc : 0 ≤ cost (2*d) N := sum_nonneg fun _ _ => (g_pos (sq_le hd) _).le
  linarith only [he N, half hd N, mul_nonneg (sq_nonneg d) hc,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (g_pos (sq_le hd) (N+1)).le]

theorem diff_le (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 2 ≤ N) :
    N*(g (2*d) (N-1)-g (2*d) N) ≤ (1/2+2*N*d^2)*g (2*d) (N-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 2 n, show n+2-1=n+1 by omega]
  push_cast
  have h := mul_le_mul_of_nonneg_left (half hd n) (show (0:ℝ) ≤ (n+1:ℝ)*d^2 by positivity)
  linarith only [h, g_two_step (2*d) n, mul_nonneg (sq_nonneg d) (g_pos (sq_le hd) (n+1)).le]

private theorem ratio (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (n : ℕ) :
    (2*n+4:ℝ)*g (2*d) (n+2) ≤ (2*n+3:ℝ)*Real.exp (-d^2)*g (2*d) (n+1) := by
  have h : (2*n+3:ℝ)*g (2*d) (n+1) ≤ (2*n+2:ℝ)*g (2*d) n := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*n+2 by positivity)
    have h₀ := mul_le_mul_of_nonneg_left (g_ratio (sq_le hd) n)
      (show (0:ℝ) ≤ 2*n+3 by positivity)
    linarith only [h₀,g_pos (sq_le hd) n]
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg d)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(d^2)))
    (mul_nonneg (show (0:ℝ) ≤ 2*n+3 by positivity) (g_pos (sq_le hd) (n+1)).le)
  linarith only [h₁,h₂,g_two_step (2*d) n]

private theorem prefactor (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (n : ℕ) :
    (n+2:ℝ)*g (2*d) (n+1)^2 ≤ Real.exp (-(n*d^2))^2 := by
  induction n with
  | zero => norm_num [g_one]
  | succ n ih =>
    have hp := g_pos (sq_le hd) (n+2)
    have hr := pow_le_pow_left₀ (show (0:ℝ) ≤ (2*n+4:ℝ)*g (2*d) (n+2) by positivity)
      (ratio hd n) 2
    have h₁ : (n+3:ℝ)*(2*n+3)^2 ≤ (n+2:ℝ)*(2*n+4)^2 := by
      linarith only [Nat.cast_nonneg (α := ℝ) n]
    have h₂ := mul_le_mul_of_nonneg_right h₁
      (show (0:ℝ) ≤ Real.exp (-d^2)^2*g (2*d) (n+1)^2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left ih
      (show (0:ℝ) ≤ (2*n+4)^2*Real.exp (-d^2)^2 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ n+3 by positivity)
    rw [Nat.cast_succ, show -((n+1:ℝ)*d^2)= -d^2+ -(n*d^2) by ring, Real.exp_add]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*n+4)^2 by positivity)
    linarith only [h₂,h₃,h₄]

private theorem exp_decay {y x : ℝ} (hy : 9 ≤ y) (hx : x ≤ 1/2-y) :
    y^2 * Real.exp x ≤ 0.081 := by
  have hh : (1000:ℝ) ≤ Real.exp 8.5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8.5/32+1)
      (Real.add_one_le_exp (8.5/32)) 32
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith only [h]
  have h₁ := Real.add_one_le_exp ((y-9)/2)
  have h₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ y/9 by linarith only [hy])
    (show y/9 ≤ Real.exp ((y-9)/2) by linarith only [hy,h₁]) 2
  have h₃ := mul_le_mul hh h₂ (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, ← Real.exp_add] at h₃
  have h₄ := h₃.trans (Real.exp_le_exp.mpr (show _ ≤ -x by push_cast; linarith))
  rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv], ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [h₄]

theorem late_bound (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 2 ≤ N)
    (hy : 9 ≤ (N:ℝ)*d^2) :
    (N*d^2) * (N*d*g (2*d) (N-1)) ≤ 0.027 := by
  let y := (N:ℝ)*d^2
  let b := g (2*d) (N-1)
  have h : (N:ℝ)*b^2 ≤ Real.exp (-((N-2:ℕ)*d^2))^2 := by
    have he := prefactor hd (N-2)
    rw [show N-2+1=N-1 by omega] at he
    rw [Nat.cast_sub hn] at he ⊢
    norm_num at he ⊢
    simpa only [sub_add_cancel] using he
  have e := exp_decay hy (show -((N-2:ℕ)*d^2) ≤ 1/2-N*d^2 by
    rw [Nat.cast_sub hn]; push_cast; linarith only [sq_le hd])
  have e₂ := pow_le_pow_left₀ (show (0:ℝ) ≤ ((N:ℝ)*d^2)^2 * Real.exp (-((N-2:ℕ)*d^2))
    by positivity) e 2
  have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ y^4 by positivity)
  have hq : (y * (N*d*b))^2 * y ≤ 0.081^2 := by
    dsimp only [y] at *
    linarith only [e₂, hh]
  have hlt : y * (N*d*b) ≤ 0.027 := by
    nlinarith only [hq, mul_le_mul_of_nonneg_left hy (sq_nonneg (y * (N*d*b)))]
  exact hlt

theorem dc_lower (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) (hn : 2 ≤ N)
    (hy : 9 ≤ (N:ℝ)*d^2) :
    (N*d^2) * (1-d*cost (2*d) N) ≤ 0.009 := by
  have h := cost_bounds hd (show 0<N by omega)
  have he := exp_decay hy (show -((N:ℝ)*d^2) ≤ 1/2-N*d^2 by linarith)
  have h₁ := mul_le_mul_of_nonneg_left h.2 (sq_nonneg ((N:ℝ)*d^2))
  have h₂ := mul_le_mul_of_nonneg_right hy (mul_nonneg (by linarith only [hy] :
    0 ≤ (N:ℝ)*d^2) h.1)
  linarith only [h₁,h₂,he]

end
end ThresholdHC.Universal.Tail
