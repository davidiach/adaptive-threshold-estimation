import ThresholdHC.Universal.BalanceIncrements

/-!
# Exact one-call moments, including the cap adjustment

These are identities for the actual finite distribution of a capped
balance walk. The adjustment changes the payment on the last surviving
prefixes. The stop events at that same depth retain their usual payment.
-/
noncomputable section
namespace ThresholdHC.Universal.Moments
open Finset

private theorem adjusted (N : ℕ) (r a b : ℝ)
    (F : ℕ → ℕ → ℝ) (G : ℕ → ℝ) (f : Outcome N → ℝ)
    (ha : ∀ j k, b * f (.inl ⟨j,k⟩) = F (j.val+1) k)
    (hb : ∀ k, b * f (.inr k) = F N k + a*G k) :
    b * (∑ o, p N r o * f o) =
      raw r N F + a*(∑ k ∈ range (N+1), alive r N k * G k) := by
  calc
    _ = ∑ o, p N r o * (b*f o) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [sum_outcome N r (fun j k => F (j+1) k) (fun k => F N k+a*G k)
        (fun o => b*f o) ha hb, raw, add_assoc, mul_sum, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun _ _ => ?_
      ring

theorem mean_z (N : ℕ) (r a : ℝ) :
    ∑ o, p N r o * z N a o = r/4*(cost r N + a*N*g r (N-1)/2) := by
  have h := adjusted N r a 4 bal (bal N) (z N a)
    (fun _ _ => by simp only [z]; ring) (fun _ => by simp only [z]; ring)
  rw [raw_first, live_first] at h
  linarith only [h]

theorem mean_sq (N : ℕ) (r a : ℝ) :
    ∑ o, p N r o * (z N a o)^2 =
      (3*cost r N - 4*N*g r N + bonus r a N)/16 := by
  have h := adjusted N r (a*(2+a)) 16 (fun j k => bal j k ^ 2)
    (fun k => bal N k ^ 2) (fun o => (z N a o)^2)
    (fun _ _ => by simp only [z]; ring) (fun _ => by simp only [z]; ring)
  rw [raw_second, live_second] at h
  unfold bonus
  linarith only [h]

theorem mean_sq_c (N : ℕ) (r a : ℝ) :
    ∑ o, p N r o * ((z N a o)^2 * (c N o:ℝ)) =
    (4*cost r N + 9*age r N - (N:ℝ)^2*(4*g r N + g r (N-1)) + N*bonus r a N)/16 := by
  have h := adjusted N r (N*a*(2+a)) 16 (fun j k => bal j k ^ 2 * j)
    (fun k => bal N k ^ 2) (fun o => (z N a o)^2 * (c N o:ℝ))
    (fun _ _ => by simp only [z, c]; ring) (fun _ => by simp only [z,c]; ring)
  rw [raw_second_cost, live_second] at h
  unfold bonus
  linarith only [h]

end ThresholdHC.Universal.Moments
