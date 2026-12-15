import ThresholdHC.Universal.GridFastTree

/-!
# Exact identification of the balanced tree with the series basis
-/
noncomputable section
namespace ThresholdHC.Universal.Series.Grid.Fast
open Finset PackedGrid

def L (P y X : ℝ) (j : ℕ) := ip P y (2*j)*ip P y (2*j+1)*(X*X)
def R (P y B : ℝ) (j : ℕ) :=
  if j = 0 then (P*P)*(P*dp P y 0)*B else P*dp P y j*(B*B)

private theorem left_identity (P y X : ℝ) (n : ℕ) :
    seg (L P y X) 0 n = (∏ i ∈ range (2*n), ip P y i) * X^(2*n) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    unfold seg at *
    rw [prod_range_succ, ih, zero_add, L, Nat.mul_succ, prod_range_succ _ (2*n+1),
        prod_range_succ _ (2*n), pow_add]
    ring

private theorem right_identity (P y B : ℝ) (j n : ℕ) :
    seg (R P y B) (j+1) n =
      P^n * (∏ i ∈ range n, dp P y (j+1+i)) * B^(2*n) := by
  induction n with
  | zero => simp [seg]
  | succ n ih =>
    unfold seg at *
    rw [prod_range_succ, ih, R, ite_eq_right (by omega), Nat.mul_succ, pow_add, pow_succ P,
        prod_range_succ _ n]
    ring

private theorem denominator (P y B : ℝ) :
    3 * seg (R P y B) 0 36 = den P y B := by
  have he : seg (R P y B) 0 36 = R P y B 0 * seg (R P y B) (0+1) 35 := by
    unfold seg
    rw [prod_range_succ', mul_comm]
    simp [Nat.add_comm]
  rw [he, right_identity, R, ite_eq_left rfl, den, prod_range_succ' _ 35]
  simp only [zero_add,Nat.add_comm 1]
  ring

private theorem factors (P y X B : ℝ) (low : Bool) (F : ℕ → ℝ) :
    (if low then 3*P-y else 3*P) * middle (L P y X) (R P y B) F 0 36 =
    ∑ j ∈ range 36, pref P y X B low j * F j := by
  unfold middle
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [zero_add, left_identity, right_identity, show 36-(j+1)=35-j by omega,
      show 2*(35-j)=70-2*j by omega, pref]
  ring

variable {b stride : ℕ} {x y P V X B : ℝ} {p v u w : Code}

theorem rep_fold (hp : Rep b stride x y p P) (hy : Rep b stride x y v V)
    (hx : Rep b stride x y u X) (hB : Rep b stride x y w B) (low : Bool)
    (f : ℕ → Code) (F : ℕ → ℝ) (hf : ∀ j < 36, Rep b stride x y (f j) (F j)) :
    Rep b stride x y (lit 3 * (fold p v u w f).right) (den P V B) ∧
    Rep b stride x y (factor p v low * (fold p v u w f).value)
      (∑ j ∈ range 36, pref P V X B low j * F j) := by
  have hl (j : ℕ) : Rep b stride x y (leaf p v u w f j).left (L P V X j) :=
    ((rep_ip hp hy (2*j)).mul (rep_ip hp hy (2*j+1))).mul (hx.mul hx)
  have hr (j : ℕ) : Rep b stride x y (leaf p v u w f j).right (R P V B j) := by
    dsimp only [leaf,R]
    split
    · exact ((hp.mul hp).mul (hp.mul (rep_dp hp hy 0))).mul hB
    · exact (hp.mul (rep_dp hp hy j)).mul (hB.mul hB)
  obtain ⟨_,hr',ht⟩ := tree_models (leaf p v u w f) (L P V X) (R P V B) F 6 0 36
    (by decide) (fun i _ hi => ⟨hl i, hr i, hf i hi⟩)
  have h3 : Rep b stride x y (lit 3) 3 := by simpa using rep_lit b stride x y 3
  have hh : Rep b stride x y (factor p v low) (if low then 3*P-V else 3*P) := by
    unfold factor
    split
    · exact (h3.mul hp).sub hy
    · exact h3.mul hp
  rw [← denominator, ← factors]
  exact ⟨h3.mul hr', hh.mul ht⟩

end ThresholdHC.Universal.Series.Grid.Fast
