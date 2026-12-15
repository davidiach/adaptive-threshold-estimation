import ThresholdHC.Universal.FiniteSound
import ThresholdHC.Universal.FiniteAlgebra
import ThresholdHC.Universal.FiniteDomain

/-!
# From integer certificates to both pointwise risk comparisons

Each real z=2d below one can be written (l+u x)/(4+4x),
with u=l+1 and x nonnegative. z=1 is a separate constant test.
-/
noncomputable section
namespace ThresholdHC.Universal.Finite
open PackedPoly Moments Reduction

theorem computed {m N b : ℕ} (hN : 0 < N) (hm : 14*N ≤ m+1)
    {x D Z d : ℝ} (hx : 0 ≤ x) (hD : 0 < D) (he : Z = 2*d*D)
    {a z : Code} (hd : Rep b x a D) (hz : Rep b x z Z)
    (ht : (test b (compute m N a z).1 && test b (compute m N a z).2) = true) :
    Tests m N d := by
  obtain ⟨hh,hc,hj,hg,hp⟩ := rows_rep hd (he ▸ hz : Rep b x z (2*d*D)) N
  have hq : Rep b x (lit 2*a*lit N*(rows a z N).prev) (H D N * g (2*d) (N-1)) := by
    have e := (((rep_lit b x 2).mul hd).mul (rep_lit b x N)).mul hp
    convert e using 1
    cases N with
    | zero => omega
    | succ n =>
      rw [H_succ D n,Nat.succ_sub_one]
      push_cast
      ring
  obtain ⟨ha,hb⟩ := margins_rep m N hd hz hh hc hj hg hq
  simp only [Bool.and_eq_true] at ht
  obtain ⟨t₁,t₂⟩ := ht
  exact margins_sound hN hm he hD (H_pos hD N) (ha.nonneg t₁ hx) (hb.nonneg t₂ hx)

theorem chart {m N : ℕ} (hN : 0 < N) (hm : 14*N ≤ m+1)
    {l u : ℕ} {d : ℝ} (hl : (l:ℝ) ≤ 8*d) (hu : 8*d < u)
    (hc : check m N l u = true) : Tests m N d := by
  let x := (8*d-l)/(u-8*d)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hd := (rep_lit (bits N) x 4).mul ((rep_lit (bits N) x 1).add (rep_input _ _))
  have hz := (rep_lit (bits N) x l).add ((rep_lit (bits N) x u).mul (rep_input _ _))
  refine computed hN hm hx (by positivity) ?_ hd hz hc
  push_cast
  have e : x*((u:ℝ)-8*d) = 8*d-l :=
    div_mul_cancel₀ _ (by linarith : (u:ℝ)-8*d ≠ 0)
  linarith only [e]

theorem checked_budget {m : ℕ} (hm : 51 ≤ m) (hc : accepts m = true)
    (d : ℝ) (hd : d ∈ Set.Ioc (0:ℝ) (1/2)) : Tests m (depth m) d := by
  have hN : 0 < depth m := by have := (depth_bounds hm).1; omega
  have hM := (depth_bounds hm).2.1
  change (pass m (depth m) && endpoint m (depth m)) = true at hc
  simp only [pass, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩ := hc
  obtain ⟨hl,hu⟩ := hd
  rcases lt_or_ge (8*d) 1 with h|h
  · exact chart hN hM (by push_cast; linarith) (by push_cast; linarith) h0
  rcases lt_or_ge (8*d) 2 with i|i
  · exact chart hN hM (by push_cast; linarith) (by push_cast; linarith) h1
  rcases lt_or_ge (8*d) 3 with j|j
  · exact chart hN hM (by push_cast; linarith) (by push_cast; linarith) h2
  rcases lt_or_ge (8*d) 4 with k|k
  · exact chart hN hM (by push_cast; linarith) (by push_cast; linarith) h3
  have e := rep_lit (bits (depth m)) 0 1
  exact computed hN hM le_rfl (by norm_num) (by push_cast; linarith) e e h4

end ThresholdHC.Universal.Finite
end
