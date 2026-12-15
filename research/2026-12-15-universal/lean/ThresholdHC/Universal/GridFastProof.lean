import ThresholdHC.Universal.GridFastBasis
import ThresholdHC.Universal.GridFastCodes
import ThresholdHC.Universal.GridSign

/-!
# Lifting the balanced integer evaluation to both real grid inequalities

The left and right running products are shared across the bias and width
terms. Each leaf holds just the remaining polynomial factor.
-/

noncomputable section
namespace ThresholdHC.Universal.Series.Grid
open Finset PackedGrid

private def biasReal (P y X : ℝ) (hi low last : Bool) (j : ℕ) :=
  let c := fun i => (C:ℝ) * coeff (kval hi) (Hval low) j i
  if j < count last then X * ip P y (2*j) * P * (c 0 * dp P y j + c 1 * P)
  else 0

private def widthReal (P y B : ℝ) (hi low : Bool) (j : ℕ) :=
  let c := fun i => (C:ℝ) * coeff (kval hi) (Hval low) j i
  let i := ip P y (2*j)
  let d := dp P y j
  B * ((if j < 35 then d*i*(c 2*P+c 3*(2*y)) else 0) +
    (c 4*d+c 5*i+c 6*P)*(P*P))

variable {x y P Y X B : ℝ} {p v u w : Code}

private theorem rep_biasLeaf (hp : Rep bits stride x y p P) (hy : Rep bits stride x y v Y)
    (hx : Rep bits stride x y u X) (hi low last : Bool) {j : ℕ} (hj : j ≤ 35) :
    Rep bits stride x y (biasLeaf p v u hi low last j) (biasReal P Y X hi low last j) := by
  dsimp only [biasReal,biasLeaf]
  split
  · have hd := rep_dp hp hy j
    have hI := rep_ip hp hy (2*j)
    have hc {i : ℕ} (h : i ≤ 6) := rep_sc x y hi low (i := i) hj h
    exact ((hx.mul hI).mul hp).mul (((hc (i:=0) (by decide)).mul hd).add
      ((hc (i:=1) (by decide)).mul hp))
  · simpa using rep_lit bits stride x y 0

private theorem rep_widthLeaf (hp : Rep bits stride x y p P) (hy : Rep bits stride x y v Y)
    (hB : Rep bits stride x y w B) (hi low : Bool) {j : ℕ} (hj : j ≤ 35) :
    Rep bits stride x y (widthLeaf p v w hi low j) (widthReal P Y B hi low j) := by
  have hd := rep_dp hp hy j
  have hI := rep_ip hp hy (2*j)
  have hc {i : ℕ} (h : i ≤ 6) := rep_sc x y hi low (i := i) hj h
  have two : Rep bits stride x y (lit 2) 2 := by simpa using rep_lit bits stride x y 2
  have last := ((((hc (i:=4) (by decide)).mul hd).add
      ((hc (i:=5) (by decide)).mul hI)).add ((hc (i:=6) (by decide)).mul hp)).mul
      (hp.mul hp)
  dsimp only [widthLeaf,widthReal]
  split
  · have h₁ := (hd.mul hI).mul (((hc (i:=2) (by decide)).mul hp).add
      ((hc (i:=3) (by decide)).mul (two.mul hy)))
    exact hB.mul (h₁.add last)
  · have h₁ : Rep bits stride x y (lit 0) 0 := by simpa using rep_lit bits stride x y 0
    exact hB.mul (h₁.add last)

private theorem biasReal_sum (P y X B : ℝ) (hi low last : Bool) :
    ∑ j ∈ range 36, pref P y X B low j * biasReal P y X hi low last j =
      (C:ℝ)*∑ j ∈ range (count last), biasTerm P y X B (kval hi) low j := by
  have hn : count last ≤ 36 := by cases last <;> decide
  rw [← sum_subset (range_mono hn) (f := fun j =>
    pref P y X B low j * biasReal P y X hi low last j) ?_, mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    dsimp only [biasReal,biasTerm]
    rw [ite_eq_left (mem_range.mp hj)]
    ring
  · intro j _ hj
    simp [biasReal,mt mem_range.mpr hj]

private theorem widthReal_sum (P y X B : ℝ) (hi low : Bool) :
    ∑ j ∈ range 36, pref P y X B low j * widthReal P y B hi low j =
      (C:ℝ)*∑ j ∈ range 36, widthTerm P y X B (kval hi) low j := by
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [widthReal,widthTerm]
  split <;> ring

theorem rep_checkFast (l h q : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi low last : Bool) (hc : checkFast l h q hi low last = true) :
    Positive l h q x y hi low last := by
  have hx' := rep_input bits stride x y
  have hy' := rep_inputY bits stride x y
  have q' := rep_lit bits stride x y
  have h1 : Rep bits stride x y (lit 1) 1 := by simpa using q' 1
  have hp : Rep bits stride x y (lit 144) 144 := by simpa using q' 144
  have hP := hp.mul (h1.add hy')
  have hX := (q' l).add ((q' h).mul hx')
  have hB := (q' q).mul (h1.add hx')
  obtain ⟨hd,hf⟩ := Fast.rep_fold hP hy' hX hB low _ _
    (fun j hj => rep_biasLeaf hP hy' hX hi low last (j:=j) (by omega))
  obtain ⟨_,hv⟩ := Fast.rep_fold hP hy' hX hB low _ _
    (fun j hj => rep_widthLeaf hP hy' hB hi low (j:=j) (by omega))
  rw [biasReal_sum] at hf
  rw [widthReal_sum] at hv
  have hS := (q' C).mul hd
  have hF := hS.add hf
  rw [← mul_add] at hF
  exact rep_packed hx hy hi low last hX hB hS hF hv hc

end ThresholdHC.Universal.Series.Grid
