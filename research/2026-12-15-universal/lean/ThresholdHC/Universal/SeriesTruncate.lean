import ThresholdHC.Universal.SeriesTail

/-!
# Five alternating enclosures used on the scaled rectangle
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

variable {N : ℕ} (hN : 72 ≤ N) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 9)

include hN hy

private theorem IA_geom :
    Geometric N (fun j => I (1/(N:ℝ)) (2*j) * A (1/(N:ℝ)) y j) := by
  refine (A_geom hN hy).decreasing (fun j hj => I_nonneg_of_le hN (by omega)) ?_
  intro j _
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 2*j ≤ 2*(j+1) by omega)

omit hy in
private theorem cfactor {j : ℕ} (h : 35 ≤ j) (hj : j ≤ N/2) :
    1/2 ≤ (2*j+1+(2*j-1)*(1/N):ℝ)/(2*j+3:ℝ) ∧
        (2*j+1+(2*j-1)*(1/N):ℝ)/(2*j+3:ℝ) ≤ 1 := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hl : (35:ℝ) ≤ j := by exact_mod_cast h
  have hu : 2*(j:ℝ) ≤ N := by exact_mod_cast (show 2*j ≤ N by omega)
  have hp : (0:ℝ) < 2*j+3 := by positivity
  have ht : (2*j-1:ℝ)*(1/N) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hn).mpr (by linarith)
  constructor
  · rw [le_div_iff₀ hp]
    linarith [mul_nonneg (show (0:ℝ) ≤ 2*j-1 by linarith) (show (0:ℝ) ≤ 1/N by positivity)]
  · rw [div_le_one hp]
    linarith

theorem C_cut : Enclosed N (Cterm (1/N) y) := by
  let q (j : ℕ) := 2/(2*j+1:ℝ)
  have he : Cterm (1/N) y =
      fun j => q j * (I (1/N) (2*j) * A (1/N) y j) := by
    ext j
    unfold q Cterm
    ring
  rw [he]
  refine (IA_geom hN hy).enclosed hN ⟨fun j _ _ => by unfold q; positivity, ?_⟩
  intro j _ _
  unfold q
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (show (2*j+1:ℝ) ≤ 2*((j+1:ℕ):ℝ)+1 by push_cast; linarith))
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem J_cut : Enclosed N (Jterm (1/N) y) := by
  let q (j : ℕ) := (2*j+1+(2*j-1)*(1/N):ℝ)/(2*j+3:ℝ)
  have he : Jterm (1/N) y =
      fun j => (q j * (2/(2*j+1:ℝ))) * (I (1/N) (2*j) * A (1/N) y j) := by
    ext j
    unfold q Jterm Cterm
    ring
  rw [he]
  refine (IA_geom hN hy).enclosed hN ⟨?_, ?_⟩
  · intro j h hj
    exact mul_nonneg (le_trans (by norm_num) (cfactor hN h hj).1) (by positivity)
  intro j h hj
  have h₀ : 0 ≤ q j := le_trans (by norm_num) (cfactor hN h hj.le).1
  have h₁ : 1/2 ≤ q j := (cfactor hN h hj.le).1
  have h₂ : q (j+1) ≤ 1 := (cfactor hN (by omega) hj).2
  rw [← mul_assoc]
  exact mul_le_mul (by linarith)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by push_cast; linarith))
    (by positivity) (by positivity)

theorem G_cut : Enclosed N (Gterm (1/N) y) := by
  have hh := (A_geom hN hy).enclosed (g := fun _ => 1) hN
    ⟨fun _ _ _ => zero_le_one, fun _ _ _ => by norm_num⟩
  simp only [one_mul] at hh
  exact hh

theorem F_cut : Enclosed N (Fterm (1/N) y) := by
  have he : Fterm (1/N) y =
      fun j => (1 / D (1/N) j) * (I (1/N) (2*j) * A (1/N) y j) := by
    ext j
    unfold Fterm
    ring
  rw [he]
  refine (IA_geom hN hy).enclosed hN
    ⟨fun _ _ hj => div_nonneg zero_le_one (D_pos hN hj).le, ?_⟩
  intro j _ hj
  have hu : 1 / D (1/N) (j+1) ≤ 3 :=
    (div_le_iff₀ (D_pos hN hj)).mpr (by linarith [(D_bounds hN hj).1])
  have hl : 1 ≤ 1 / D (1/N) j := (one_le_div (D_pos hN hj.le)).mpr (D_bounds hN hj.le).2
  linarith

/-- After the constant term, H has the opposite sign convention. -/
theorem H_cut :
    let f := Hterm (1/N) y
    (∑ j ∈ range 35, f j) ≤ (∑ j ∈ range (N/2+1), f j) ∧
    (∑ j ∈ range (N/2+1), f j) ≤ (∑ j ∈ range 36, f j) := by
  let q (j : ℕ) := (j-1/2:ℝ) / D (1/N) j
  have he : (fun j => -Hterm (1/N) y j) =
      fun j => q j * A (1/N) y j := by
    ext j
    unfold q Hterm
    ring
  have hh : Slow N q := by
    constructor
    · intro j h hj
      have hl : (35:ℝ) ≤ j := by exact_mod_cast h
      exact div_nonneg (by linarith) (D_pos hN hj).le
    intro j h hj
    have hl : (35:ℝ) ≤ j := by exact_mod_cast h
    have hu : q (j+1) ≤ 3*((j:ℝ)+1/2) := by
      unfold q
      rw [div_le_iff₀ (D_pos hN hj)]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (D_bounds hN hj).1
        (show (0:ℝ) ≤ 3*(j+1/2) by positivity)]
    have hi : j-1/2 ≤ q j := by
      unfold q
      rw [le_div_iff₀ (D_pos hN hj.le)]
      exact mul_le_of_le_one_right (by linarith) (D_bounds hN hj.le).2
    linarith
  have hr := (A_geom hN hy).enclosed hN hh
  rw [← he] at hr
  simp only [Enclosed, sum_neg_distrib, neg_le_neg_iff] at hr
  exact hr.symm

end ThresholdHC.Universal.Series
end
