import ThresholdHC.Universal.GridDefs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coverage of the three charts for the large-cap rectangle

In each chart the nonnegative coordinates x and y describe half-open
intervals. Radial limits give the closed upper and right edges,
including their common corner.
-/

noncomputable section
namespace ThresholdHC.Universal.Series.Grid
open Finset Set

theorem safe_of_signs (p : ℕ) (X B S F V : ℝ)
    (hp : 0 < (p:ℝ)) (hB : 0 < B) (hS : 0 < S)
    (h1 : 0 ≤ (4*1011^2*(p:ℝ))*S^2 - 2000^2 * ((p:ℝ)*F^2+36*V^2))
    (h2 : 0 ≤ (4*1011^2*(p:ℝ)*(288-p))*S^2*B^2 -
      2000^2*9*2304*((p:ℝ)*F^2+36*V^2)*X^2) :
    Safe (3*X/B) ((p:ℝ)/9) (F/S) (V/S) := by
  constructor
  · norm_num
    field_simp
    linarith only [h1]
  · norm_num
    field_simp
    linarith only [h2]

def Charts : Prop :=
  ∀ l h q : ℕ, (l=0 ∧ h=1 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=2) →
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ hi low last : Bool,
    let P := 144*(1+y)
    let t := 2*y/P
    let B := (q:ℝ)*(1+x)
    let X := (l:ℝ)+h*x
    let u := 3*X/B
    let k := kval hi
    let n : ℕ := if last then 36 else 35
    let H := Hval low*(if low then 1-t/6 else 1)
    Safe u k (truncatedBias t u k H n) (truncatedWidth t u k H)

private theorem open_charts (hc : Charts) {t u : ℝ}
    (ht : t ∈ Ico (0:ℝ) (1/72)) (hu : u ∈ Ico (0:ℝ) 3)
    (hi low last : Bool) :
    let k := kval hi
    let n : ℕ := if last then 36 else 35
    let H := Hval low*(if low then 1-t/6 else 1)
    Safe u k (truncatedBias t u k H n) (truncatedWidth t u k H) := by
  let y := 72*t/(1-72*t)
  have hy₀ : 0 < 1-72*t := by linarith [ht.2]
  have hy : 0 ≤ y := div_nonneg (by linarith [ht.1]) hy₀.le
  have ht' : 2*y/(144*(1+y)) = t := by
    rw [div_eq_iff (by positivity)]
    unfold y
    field_simp
    ring
  suffices hh : ∃ l h q : ℕ,
      ((l=0 ∧ h=1 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=4) ∨ (l=1 ∧ h=2 ∧ q=2)) ∧
      0 < (q:ℝ) ∧ 3*(l:ℝ) ≤ q*u ∧ q*u < 3*(h:ℝ) by
    obtain ⟨l,h,q,hs,hq,hl,hr⟩ := hh
    let x := ((q:ℝ)*u-3*l)/(3*h-q*u)
    have hx₀ : 0 < 3*(h:ℝ)-q*u := sub_pos.mpr hr
    have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hl) hx₀.le
    have hu' : 3*((l:ℝ)+h*x)/(q*(1+x)) = u := by
      rw [div_eq_iff (by positivity)]
      unfold x
      field_simp
      ring
    have hsafe := hc l h q hs x y hx hy hi low last
    dsimp only at hsafe ⊢
    rw [ht',hu'] at hsafe
    exact hsafe
  by_cases h : u < 3/4
  · refine ⟨0,1,4,Or.inl ⟨rfl,rfl,rfl⟩,?_⟩
    norm_num
    constructor <;> linarith [hu.1]
  by_cases h' : u < 3/2
  · refine ⟨1,2,4,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),?_⟩
    norm_num
    constructor <;> linarith
  refine ⟨1,2,2,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩),?_⟩
  norm_num
  constructor <;> linarith [hu.2]

private theorem at_one {f : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (h : ∀ z ∈ Ico (0:ℝ) 1, f z ≤ a) : f 1 ≤ a := by
  have h₁ : (1:ℝ) ∈ closure (Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have h₂ : ContinuousWithinAt f (Ico 0 1) 1 :=
    (hc 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
  have h₃ : f '' Ico (0:ℝ) 1 ⊆ Iic a := by
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  exact closure_minimal h₃ isClosed_Iic (h₂.mem_closure_image h₁)

private theorem continuous_terms (T U H : ℝ → ℝ) (k : ℝ) (n : ℕ) (hn : n ≤ 36)
    (hT : ContinuousOn T (Icc 0 1)) (hU : ContinuousOn U (Icc 0 1))
    (hH : ContinuousOn H (Icc 0 1)) (ht : ∀ z ∈ Icc (0:ℝ) 1, T z ≤ 1/72) :
    ContinuousOn (fun z => truncatedBias (T z) (U z) k (H z) n) (Icc 0 1) ∧
    ContinuousOn (fun z => truncatedWidth (T z) (U z) k (H z)) (Icc 0 1) := by
  let s := Icc (0:ℝ) 1
  have cI (j : ℕ) : ContinuousOn (fun z => I (T z) j) s :=
    continuousOn_const.sub (hT.const_mul _)
  have cD (j : ℕ) : ContinuousOn (fun z => D (T z) j) s :=
    continuousOn_const.sub (hT.const_mul _)
  have hD (j : ℕ) (hj : j < 36) (z : ℝ) (hz : z ∈ s) : 0 < D (T z) j := by
    have hle : (j:ℝ) < 36 := by exact_mod_cast hj
    unfold D
    linarith [mul_le_mul_of_nonneg_left (ht z hz) (show (0:ℝ) ≤ j+1/2 by positivity)]
  have cA (j : ℕ) (hj : j < 36) : ContinuousOn (fun z => A (T z) (U z ^ 2) j) s := by
    unfold A
    refine ContinuousOn.div (ContinuousOn.mul ((((hU.pow 2).neg.pow j).div_const _)) ?_) ?_ ?_
    · exact continuousOn_finsetProd _ fun i _ => cI i
    · exact continuousOn_finsetProd _ fun i _ => cD i
    · intro z hz
      exact (prod_pos fun i hi => hD i ((mem_range.mp hi).trans hj) z hz).ne'
  have cC (j : ℕ) (hj : j < 36) : ContinuousOn (fun z => Cterm (T z) (U z ^ 2) j) s :=
    (((cI _).const_mul _).mul (cA j hj)).div_const _
  have cJ (j : ℕ) (hj : j < 36) : ContinuousOn (fun z => Jterm (T z) (U z ^ 2) j) s :=
    ((continuousOn_const.add (hT.const_mul _)).div_const _).mul (cC j hj)
  have cF (j : ℕ) (hj : j < 36) : ContinuousOn (fun z => Fterm (T z) (U z ^ 2) j) s :=
    ((cI _).mul (cA j hj)).div (cD _) (fun z hz => (hD j hj z hz).ne')
  have cW (j : ℕ) (hj : j < 36) : ContinuousOn (fun z => Hterm (T z) (U z ^ 2) j) s :=
    ((cA j hj).const_mul _).div (cD _) (fun z hz => (hD j hj z hz).ne')
  have cs (p : ℝ → ℝ → ℕ → ℝ)
      (hp : ∀ j : ℕ, j < 36 → ContinuousOn (fun z => p (T z) (U z ^ 2) j) s)
      (l : ℕ) (hl : l ≤ 36) :
      ContinuousOn (fun z => ∑ j ∈ range l, p (T z) (U z ^ 2) j) s :=
    continuousOn_finsetSum _ fun j hj => hp j (lt_of_lt_of_le (mem_range.mp hj) hl)
  constructor
  · exact continuousOn_const.sub ((hU.mul hH).mul ((cs _ cC n hn).add
      (((cs _ cF n hn).const_mul _).div_const _)))
  · have cL : ContinuousOn (fun z => 0.27/2+3*1.025/(32*0.27)+4*0.078*T z/(32*0.27)) s :=
      continuousOn_const.add ((hT.const_mul _).div_const _)
    exact hH.mul (((((cL.mul (cs _ cC 35 (by decide))).add
      ((cs _ cJ 35 (by decide)).const_mul _)).sub
      ((cs Gterm cA 36 le_rfl).const_mul _)).sub
      ((cs _ cF 36 le_rfl).const_mul _)).add ((cs _ cW 36 le_rfl).const_mul _))

theorem rectangle_of_charts (hc : Charts) : Rectangle := by
  intro t ht u hu k hk h hh n hn
  obtain ⟨hi,rfl⟩ : ∃ b : Bool, k = kval b := by
    rcases hk with h|h
    · exact ⟨false, by rw [h]; norm_num [kval]⟩
    · exact ⟨true, by rw [h]; norm_num [kval]⟩
  obtain ⟨low,rfl⟩ : ∃ b : Bool, h = Hval b*(if b then 1-t/6 else 1) := by
    rcases hh with h|h
    · exact ⟨true, by rw [h]; norm_num [Hval]⟩
    · exact ⟨false, by rw [h]; norm_num [Hval]⟩
  obtain ⟨last,rfl⟩ : ∃ b : Bool, n = if b then 36 else 35 := by
    rcases hn with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let T (z : ℝ) := z*t
  let U (z : ℝ) := z*u
  let H (z : ℝ) := Hval low*(if low then 1-T z/6 else 1)
  have cT : ContinuousOn T (Icc 0 1) := continuousOn_id.mul_const _
  have cU : ContinuousOn U (Icc 0 1) := continuousOn_id.mul_const _
  have cH : ContinuousOn H (Icc 0 1) := by
    cases low
    · change ContinuousOn (fun _ : ℝ => Hval false * 1) (Icc 0 1)
      exact continuousOn_const
    · change ContinuousOn (fun z : ℝ => Hval true * (1 - T z/6)) (Icc 0 1)
      exact (continuousOn_const.sub (cT.div_const _)).const_mul _
  have hT (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : T z ≤ 1/72 :=
    (mul_le_of_le_one_left ht.1 hz.2).trans ht.2
  have c := continuous_terms T U H (kval hi) (if last then 36 else 35) (by rcases hn with h|h <;> omega)
      cT cU cH hT
  let F (z : ℝ) := truncatedBias (T z) (U z) (kval hi) (H z) (if last then 36 else 35)
  let V (z : ℝ) := truncatedWidth (T z) (U z) (kval hi) (H z)
  have hsafe (z : ℝ) (hz : z ∈ Ico (0:ℝ) 1) : Safe (U z) (kval hi) (F z) (V z) := by
    have h₀ : T z ∈ Ico (0:ℝ) (1/72) :=
      ⟨mul_nonneg hz.1 ht.1, (mul_le_mul_of_nonneg_left ht.2 hz.1).trans_lt
        (mul_lt_of_lt_one_left (by norm_num) hz.2)⟩
    have h₁ : U z ∈ Ico (0:ℝ) 3 :=
      ⟨mul_nonneg hz.1 hu.1, (mul_le_mul_of_nonneg_left hu.2 hz.1).trans_lt
        (mul_lt_of_lt_one_left (by norm_num) hz.2)⟩
    exact open_charts hc h₀ h₁ hi low last
  have cL : ContinuousOn (fun z => F z ^ 2 / 4 + V z ^ 2 / kval hi) (Icc 0 1) :=
    ((c.1.pow _).div_const _).add ((c.2.pow _).div_const _)
  have result : Safe (U 1) (kval hi) (F 1) (V 1) :=
    ⟨at_one cL fun z hz => (hsafe z hz).1,
      at_one ((cU.pow 2).mul cL) fun z hz => (hsafe z hz).2⟩
  simpa only [F,V,H,T,U,one_mul] using result

end ThresholdHC.Universal.Series.Grid
end
