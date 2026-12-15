import Mathlib.Basic.Real.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import ThresholdHC.SharpConstants.CompletedAverages
import ThresholdHC.SharpConstants.HeatTransfer

noncomputable section
/-!
# Rescaling the finite window bound

Divide by the budget before passing to the normalized work and variance
and the two vanishing higher moments.
-/

namespace ThresholdHC.SharpConstants

theorem budget_normalize {b m j c v W V M δ s L : ℝ} (hb : 0 < b) (hd : 0 < δ)
    (hs : 0 < s)
    (h : j*v ≤ (1+δ)*m^2 * M + (1+1/δ)*(4*(m+1-j)*v) + δ/b*(j*V + 3*(j*v)^2) +
      b/δ*(j*W / (b - j*c)^2 + m*W / (m*c-b)^2))
    (hM : b*M/s^2 ≤ L) (h_j : j*c < b) (h_m : b < m*c) :
    let x := j*s/b
    let y := m*s/b
    let D := v/s
    let A := c/s
    let z := V/(b*s)
    let w := W/(b*s)
    x*D ≤ (1+δ)*y^2*L + (1+1/δ)*(4*(y+s/b-x)*D) + δ*(x*z + 3*(x*D)^2) +
      1/δ*(x*w/(1-x*A)^2 + y*w/(y*A-1)^2) := by
  intro x y D A z w
  have he : x*D = j*v/b := by unfold x D; field_simp
  have he' : (1+δ)*m^2*M/b ≤ (1+δ)*y^2*L := by
    refine le_trans (b := (1+δ)*y^2*(b*M/s^2)) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hM (by positivity))
    unfold y
    field_simp
  have hf : (1+1/δ)*(4*(m+1-j)*v)/b = (1+1/δ)*(4*(y+s/b-x)*D) := by
    unfold x y D
    field_simp
  have hg : δ/b*(j*V + 3*(j*v)^2)/b = δ*(x*z + 3*(x*D)^2) := by
    rw [he]
    unfold x z
    field_simp
  have he₁ : 1-x*A = (b-j*c)/b := by unfold x A; field_simp
  have he₂ : y*A-1 = (m*c-b)/b := by unfold y A; field_simp
  have hh : b/δ*(j*W / (b-j*c)^2 + m*W / (m*c-b)^2)/b =
      1/δ*(x*w/(1-x*A)^2 + y*w/(y*A-1)^2) := by
    rw [he₁, he₂]
    unfold x y w
    have hu := sub_pos.mpr h_j
    have hv := sub_pos.mpr h_m
    field_simp
  conv_lhs => rw [he]
  refine (div_le_div_of_nonneg_right h hb.le).trans ?_
  rw [add_div, add_div, add_div, hf, hg, hh]
  exact add_le_add_left (add_le_add_left (add_le_add_left he' _) _) _

end ThresholdHC.SharpConstants
end

/-!
# Concentration of the number of completed calls

For each of two deterministic sample sizes use Chebyshev on the total
cost. The two tails of the random count are controlled separately, without
any independence assumptions between cost and score of the same call.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A]

theorem budget_fixed_sum (μ : Measure A) [IsProbabilityMeasure μ]
    (C : A → ℝ) (hc : Measurable C) (hc2 : MemLp C 2 μ) (j : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let T := fun ω : ℕ → A => ∑ i ∈ range j, C (ω i)
    MemLp T 2 P ∧ (∫ ω, T ω ∂P) = j * (∫ x, C x ∂μ) ∧
      variance T P = j * variance C μ := by
  intro P T
  let Y := fun (i : ℕ) (ω : ℕ → A) => C (ω i)
  have hY (i : ℕ) : MemLp (Y i) 2 P :=
    hc2.comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i)
  have hi : iIndepFun Y P := iIndepFun_infinitePi (X := fun _ => C) (fun _ => hc)
  refine ⟨memLp_finsetSum (f := Y) _ (fun i _ => hY i), ?_, ?_⟩
  · unfold T
    rw [integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp only [Y, P, budget_integral_eval μ hc, sum_const, card_range, nsmul_eq_mul]
  · have hT : T = ∑ i ∈ range j, Y i := by ext ω; simp [T, Y]
    have hv (i : ℕ) : variance (Y i) P = variance C μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).variance_fun_comp hc.aemeasurable
    rw [hT, IndepFun.variance_sum (fun i _ => hY i) (fun _ _ _ _ hij => hi.indepFun hij)]
    simp only [hv, sum_const, card_range, nsmul_eq_mul]

theorem budget_bad_count (μ : Measure A) [IsProbabilityMeasure μ]
    (C : A → ℝ) (hc : Measurable C) (hC : ∀ x, 1 ≤ C x)
    (hc2 : Integrable (fun x => C x ^ 2) μ) (j m b : ℕ)
    (hj : j * (∫ x, C x ∂μ) < b) (hm : (b:ℝ) < m * (∫ x, C x ∂μ)) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    let c := ∫ x, C x ∂μ
    let W := ∫ x, C x ^ 2 ∂μ
    P.real {ω | completedCount C b ω < j ∨ m < completedCount C b ω} ≤
      j*W / (b - j*c)^2 + m*W / (m*c-b)^2 := by
  intro P c W
  let T (k : ℕ) (ω : ℕ → A) := ∑ i ∈ range k, C (ω i)
  have h2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hc2
  have htail (k : ℕ) (d : ℝ) (hd : 0 < d) :
      P.real {ω | d ≤ |T k ω - k*c|} ≤ k*W / d^2 := by
    obtain ⟨ht, ht', hv⟩ := budget_fixed_sum μ C hc h2 k
    have hu := meas_ge_le_variance_div_sq ht hd
    rw [ht', hv] at hu
    refine le_trans (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu) ?_
    rw [ENNReal.toReal_ofReal (div_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (variance_nonneg _ _)) (sq_nonneg _))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (variance_le_expectation_sq hc.aestronglyMeasurable)
        (Nat.cast_nonneg k)) (sq_nonneg _)
  have hj' := htail j _ (sub_pos.mpr hj)
  have hm' := htail m _ (sub_pos.mpr hm)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hj' hm'))
  rintro ω (h | h)
  · left
    have ht : (b:ℝ) < T j ω := lt_of_not_ge (fun hh => h.not_ge (le_completedCount hC hh))
    change (b:ℝ)-j*c ≤ |T j ω-j*c|
    exact (sub_le_sub ht.le (le_refl _)).trans (le_abs_self _)
  · right
    have ht : T m ω ≤ b := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono h.le) ?_) (completedCount_fits C b ω)
      exact fun _ _ _ => le_trans zero_le_one (hC _)
    change (m:ℝ)*c-b ≤ |T m ω - m*c|
    exact le_trans (by linarith only [ht] : (m:ℝ)*c-b ≤ -(T m ω - m*c)) (neg_le_abs _)

end ThresholdHC.SharpConstants
end

/-!
# Deterministic-length score sums

The fourth moment of the sum of two independent centered variables
contains one mixed term, six times the product of their second moments.
Iterating the identity on the stream gives an upper bound uniform in
the distribution of the one-call score.
-/

noncomputable section
namespace ThresholdHC.SharpConstants

open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A]

private theorem budget_integrable_cube {μ : Measure A} {X : A → ℝ}
    (h2 : MemLp X 2 μ) (h4 : Integrable (fun x => X x ^ 4) μ) :
    Integrable (fun x => X x ^ 3) μ := by
  refine (h2.integrable_sq.add h4).mono' (h2.aestronglyMeasurable.pow 3)
    (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_pow]
  change |X x|^3 ≤ X x^2 + X x^4
  rw [← sq_abs, show X x^4 = |X x|^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  nlinarith [sq_nonneg (|X x| - |X x|^2), pow_nonneg (abs_nonneg (X x)) 3]

private theorem budget_fourth_add {μ : Measure A} [IsProbabilityMeasure μ]
    {X Y : A → ℝ} (h : IndepFun X Y μ) (hx : MemLp X 2 μ) (hy : MemLp Y 2 μ)
    (hx4 : Integrable (fun x => X x ^ 4) μ) (hy4 : Integrable (fun x => Y x ^ 4) μ)
    (hx0 : (∫ x, X x ∂μ) = 0) (hy0 : (∫ x, Y x ∂μ) = 0) :
    Integrable (fun x => (X x + Y x)^4) μ ∧
    (∫ x, (X x + Y x)^4 ∂μ) = (∫ x, X x^4 ∂μ) + (∫ x, Y x^4 ∂μ) +
      6 * (∫ x, X x^2 ∂μ) * (∫ x, Y x^2 ∂μ) := by
  have hx1 := hx.integrable (by norm_num)
  have hy1 := hy.integrable (by norm_num)
  have hx3 := budget_integrable_cube hx hx4
  have hy3 := budget_integrable_cube hy hy4
  have hp (k : ℕ) : Measurable (fun x : ℝ => x^k) := measurable_id.pow_const k
  have h31 : IndepFun (fun x => X x^3) Y μ := h.comp (hp 3) measurable_id
  have h22 : IndepFun (fun x => X x^2) (fun x => Y x^2) μ := h.comp (hp 2) (hp 2)
  have h13 : IndepFun X (fun x => Y x^3) μ := h.comp measurable_id (hp 3)
  have hi31 : Integrable (fun x => 4*(X x^3*Y x)) μ := (h31.integrable_mul hx3 hy1).const_mul 4
  have hi22 : Integrable (fun x => 6*(X x^2*Y x^2)) μ := (h22.integrable_mul hx.integrable_sq hy.integrable_sq).const_mul 6
  have hi13 : Integrable (fun x => 4*(X x*Y x^3)) μ := (h13.integrable_mul hx1 hy3).const_mul 4
  have hi : Integrable (fun x => X x^4 + Y x^4) μ := hx4.add hy4
  have hi' : Integrable (fun x => X x^4 + Y x^4 + 4*(X x^3*Y x)) μ := hi.add hi31
  have hi'' : Integrable (fun x => X x^4 + Y x^4 + 4*(X x^3*Y x) + 4*(X x*Y x^3)) μ := hi'.add hi13
  have he : (fun x => (X x + Y x)^4) =
      fun x => X x^4 + Y x^4 + 4*(X x^3*Y x) + 4*(X x*Y x^3) + 6*(X x^2*Y x^2) := by
    funext x
    ring
  rw [he]
  refine ⟨hi''.add hi22, ?_⟩
  rw [integral_add hi'' hi22, integral_add hi' hi13, integral_add hi hi31, integral_add hx4 hy4,
    integral_const_mul, integral_const_mul, integral_const_mul,
    h31.integral_fun_mul_eq_mul_integral hx3.aestronglyMeasurable hy1.aestronglyMeasurable,
    h13.integral_fun_mul_eq_mul_integral hx1.aestronglyMeasurable hy3.aestronglyMeasurable,
    h22.integral_fun_mul_eq_mul_integral hx.integrable_sq.aestronglyMeasurable
      hy.integrable_sq.aestronglyMeasurable, hx0, hy0]
  ring

theorem budget_sum_moments (μ : Measure A) [IsProbabilityMeasure μ]
    (Z : A → ℝ) (hz : Measurable Z) (hz2 : MemLp Z 2 μ)
    (hz4 : Integrable (fun x => Z x ^ 4) μ) (h0 : (∫ x, Z x ∂μ) = 0) (j : ℕ) :
    let U := fun ω : ℕ → A => ∑ i ∈ range j, Z (ω i)
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    Integrable (fun ω => U ω ^ 2) P ∧ Integrable (fun ω => U ω ^ 4) P ∧
    (∫ ω, U ω ^ 2 ∂P) = j * variance Z μ ∧
    (∫ ω, U ω ^ 4 ∂P) ≤ j * (∫ x, Z x ^ 4 ∂μ) + 3 * (j * variance Z μ) ^ 2 := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let Y := fun (i : ℕ) (ω : ℕ → A) => Z (ω i)
  let T := fun (k : ℕ) (ω : ℕ → A) => ∑ i ∈ range k, Z (ω i)
  have he (k : ℕ) : MemLp (T k) 2 P ∧ (∫ ω, T k ω ∂P) = 0 ∧
      (∫ ω, T k ω ^ 2 ∂P) = k * variance Z μ := by
    obtain ⟨ht, ht', hv⟩ := budget_fixed_sum μ Z hz hz2 k
    rw [h0, mul_zero] at ht'
    exact ⟨ht, ht', (variance_of_integral_eq_zero ht.aemeasurable ht').symm.trans hv⟩
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨_, hj4, hj2, hle⟩ := ih
    obtain ⟨ht, ht0, _⟩ := he j
    have mp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j
    have hy : MemLp (Y j) 2 P := hz2.comp_measurePreserving mp
    have hy0 : (∫ ω, Y j ω ∂P) = 0 := (budget_integral_eval μ hz j).trans h0
    have hy4 : Integrable (fun ω => Y j ω ^ 4) P := mp.integrable_comp_of_integrable hz4
    have hi : iIndepFun Y P := iIndepFun_infinitePi (X := fun _ => Z) (fun _ => hz)
    have hind : IndepFun (T j) (Y j) P := by
      rw [show T j = ∑ i ∈ range j, Y i by ext ω; simp [T, Y]]
      exact hi.indepFun_sum_range_succ (fun i => hz.comp (measurable_pi_apply i)) j
    obtain ⟨ha, ha'⟩ := budget_fourth_add hind ht hy hj4 hy4 ht0 hy0
    have heq : T (j+1) = fun ω => T j ω + Y j ω := by ext ω; simp [T, Y, sum_range_succ]
    have hv : (∫ ω, Y j ω^2 ∂P) = variance Z μ :=
      (budget_integral_eval μ (hz.pow_const 2) j).trans
        (variance_of_integral_eq_zero hz.aemeasurable h0).symm
    have hw : (∫ ω, Y j ω^4 ∂P) = (∫ x, Z x^4 ∂μ) :=
      budget_integral_eval μ (hz.pow_const 4) j
    refine ⟨(he (j+1)).1.integrable_sq, ?_, (he (j+1)).2.2, ?_⟩
    · change Integrable (fun ω => T (j+1) ω ^ 4) P
      rw [heq]
      exact ha
    · change (∫ ω, T (j+1) ω ^ 4 ∂P) ≤ _
      change (∫ ω, T j ω ^ 4 ∂P) ≤ _ at hle
      change (∫ ω, T j ω ^ 2 ∂P) = _ at hj2
      rw [heq, ha', hw, hv, hj2, Nat.cast_succ]
      linarith only [hle, sq_nonneg (variance Z μ)]

end ThresholdHC.SharpConstants
end

/-!
# Comparing a completed sum to a nearby deterministic sum

The first unfinished call has a predictable inclusion indicator. Its
overshoot is bounded by the sum of squares in the comparison window.
This argument needs centering and permits arbitrary dependence between
the cost and reward within a single call.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

private theorem window_indep {j : ℕ} {Y : (ℕ → A) → ℝ} (hY : Measurable Y)
    (he : ∀ ω ω', (∀ i, i ≠ j → ω i = ω' i) → Y ω = Y ω') :
    IndepFun Y (fun ω => ω j) 𝓟 := by
  have hi : iIndepFun (fun i (ω : ℕ → A) => ω i) 𝓟 :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  let S := {i : ℕ | i ≠ j}
  let idx : ℕ → S := fun i => if h : i = j then ⟨j+1, by change j+1 ≠ j; omega⟩ else ⟨i, h⟩
  let G := fun (w : S → A) => Y (fun i => w (idx i))
  have hg : Measurable G := hY.comp (Measurable.of_eval (fun i => measurable_pi_apply (idx i)))
  have heq : Y = G ∘ (fun (ω : ℕ → A) (i : S) => ω i) := by
    funext ω
    apply he
    intro i hi
    simp [idx,hi]
  rw [heq]
  have h := hi.indepFun_set S {j} (by simp [Set.disjoint_left,S]) (fun i => measurable_pi_apply i)
  exact h.comp hg (measurable_pi_apply (⟨j, by simp⟩ : ({j} : Set ℕ)))

private theorem window_square {C Z : A → ℝ} (hc : Measurable C) (hz : Measurable Z)
    (hz2 : MemLp Z 2 μ) (h0 : (∫ x, Z x ∂μ) = 0) (b : ℕ) (s : Finset ℕ) :
    let F (i : ℕ) (ω : ℕ → A) := if (∑ l ∈ range i, C (ω l)) ≤ b then Z (ω i) else 0
    let T (ω : ℕ → A) := ∑ i ∈ s, F i ω
    Integrable (fun ω => T ω ^ 2) 𝓟 ∧
      (∫ ω, T ω ^ 2 ∂𝓟) ≤ s.card * variance Z μ := by
  intro F T
  have hm (i : ℕ) : MeasurableSet {ω : ℕ → A | (∑ l ∈ range i, C (ω l)) ≤ b} :=
    measurableSet_le (by fun_prop) measurable_const
  have hF (i : ℕ) : Measurable (F i) := Measurable.ite (hm i) (by fun_prop) measurable_const
  have hL (i : ℕ) : MemLp (F i) 2 𝓟 := by
    rw [memLp_two_iff_integrable_sq (hF i).aestronglyMeasurable]
    have hZ := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
      hz2.integrable_sq
    refine hZ.mono' ((hF i).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖F i ω ^ 2‖ ≤ Z (ω i) ^ 2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold F
    split <;> simp [sq_nonneg]
  have hdiag (i : ℕ) : (∫ ω, F i ω * F i ω ∂𝓟) ≤ variance Z μ := by
    rw [variance_eq_sub hz2,h0,zero_pow (by decide : 2 ≠ 0),sub_zero]
    change _ ≤ ∫ x, Z x ^ 2 ∂μ
    rw [← budget_integral_eval μ (hz.pow_const 2) i]
    have hZ := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
      hz2.integrable_sq
    apply integral_mono ((hL i).integrable_mul (hL i)) hZ
    intro ω
    change F i ω * F i ω ≤ Z (ω i) ^ 2
    unfold F
    split <;> simp [←sq,sq_nonneg]
  have hoff (i j : ℕ) (hij : i < j) : (∫ ω, F i ω * F j ω ∂𝓟) = 0 := by
    let Y (ω : ℕ → A) := if (∑ l ∈ range j, C (ω l)) ≤ b then F i ω else 0
    have hY : Measurable Y := Measurable.ite (hm j) (hF i) measurable_const
    have hI : IndepFun Y (fun ω => Z (ω j)) 𝓟 := by
      refine (window_indep (j := j) hY ?_).comp measurable_id hz
      intro ω ω' he
      have hs (k : ℕ) (hk : k ≤ j) :
          (∑ l ∈ range k, C (ω l)) = ∑ l ∈ range k, C (ω' l) :=
        sum_congr rfl fun l hl => by rw [he l ((mem_range.mp hl).trans_le hk).ne]
      unfold Y F
      rw [hs _ le_rfl,hs _ hij.le,he i hij.ne]
    have he (ω : ℕ → A) : F i ω * F j ω = Y ω * Z (ω j) := by
      unfold Y F
      split_ifs <;> simp
    simp_rw [he]
    rw [hI.integral_fun_mul_eq_mul_integral hY.aestronglyMeasurable
        (hz.comp (measurable_pi_apply j)).aestronglyMeasurable,budget_integral_eval μ hz,h0,mul_zero]
  have hprod (i : ℕ) (_ : i ∈ s) (j : ℕ) (_ : j ∈ s) :
      Integrable (fun ω => F i ω * F j ω) 𝓟 := (hL i).integrable_mul (hL j)
  have hrow (i : ℕ) (hi : i ∈ s) :
      Integrable (fun ω => ∑ j ∈ s, F i ω * F j ω) 𝓟 := integrable_finsetSum _ (hprod i hi)
  have he (ω : ℕ → A) : T ω ^ 2 = ∑ i ∈ s, ∑ j ∈ s, F i ω * F j ω := by
    simp only [T,sq,sum_mul,mul_sum]
    exact sum_comm
  simp_rw [he]
  refine ⟨integrable_finsetSum _ hrow,?_⟩
  rw [integral_finsetSum _ hrow,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [integral_finsetSum _ (hprod i hi),sum_eq_single_of_mem i hi]
  · exact hdiag i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h|h
    · simpa only [mul_comm] using hoff j i h
    · exact hoff i j h

theorem budget_window {C Z : A → ℝ} (hC : ∀ x, 1 ≤ C x)
    (hc : Measurable C) (hz : Measurable Z)
    (hz2 : MemLp Z 2 μ) (h0 : (∫ x, Z x ∂μ) = 0) (b j m : ℕ) (hjm : j ≤ m) :
    ∃ E : (ℕ → A) → ℝ, Integrable E 𝓟 ∧ (∀ ω, 0 ≤ E ω) ∧
      (∫ ω, E ω ∂𝓟) ≤ 4*((m:ℝ)+1-j)*variance Z μ ∧
      ∀ ω, j ≤ completedCount C b ω → completedCount C b ω ≤ m →
        ((∑ i ∈ range (completedCount C b ω), Z (ω i)) -
          (∑ i ∈ range j, Z (ω i)))^2 ≤ E ω := by
  let s := Ico j (m+1)
  let F (i : ℕ) (ω : ℕ → A) := if (∑ l ∈ range i, C (ω l)) ≤ b then Z (ω i) else 0
  let T (ω : ℕ → A) := ∑ i ∈ s, F i ω
  let W (ω : ℕ → A) := ∑ i ∈ s, Z (ω i)^2
  have hw (i : ℕ) (_ : i ∈ s) : Integrable (fun ω => Z (ω i)^2) 𝓟 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).integrable_comp_of_integrable
      hz2.integrable_sq
  have hW : Integrable W 𝓟 := integrable_finsetSum _ hw
  have hW' : (∫ ω, W ω ∂𝓟) = s.card * variance Z μ := by
    unfold W
    rw [integral_finsetSum _ hw,variance_eq_sub hz2,h0,zero_pow (by decide : 2 ≠ 0),sub_zero]
    simp_rw [budget_integral_eval μ (hz.pow_const 2),sum_const,nsmul_eq_mul]
    rfl
  have hw0 (ω) : 0 ≤ W ω := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ht,ht'⟩ := window_square hc hz hz2 h0 b s
  change Integrable (fun ω => T ω ^ 2) 𝓟 at ht
  change (∫ ω, T ω ^ 2 ∂𝓟) ≤ s.card * variance Z μ at ht'
  refine ⟨fun ω => 2 * (T ω ^ 2 + W ω),(ht.add hW).const_mul 2,
    fun ω => mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (hw0 _)),?_,?_⟩
  · have hs : (s.card:ℝ) = (m:ℝ)+1-j := by
      unfold s
      rw [Nat.card_Ico,Nat.cast_sub (by omega),Nat.cast_succ]
    rw [integral_const_mul,integral_add ht hW,hW',← hs]
    linarith
  · intro ω hj hm
    let k := completedCount C b ω
    have hT : T ω = ∑ i ∈ Ico j (k+1), Z (ω i) := by
      have hsub : Ico j (k+1) ⊆ s := fun i hi =>
        mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le (Nat.succ_le_succ hm)⟩
      unfold T
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ite_eq_left ?_
        have hle : i ≤ k := Nat.le_of_lt_succ (mem_Ico.mp hi).2
        exact (sum_le_sum_of_subset_of_nonneg (range_mono hle)
          (fun l _ _ => zero_le_one.trans (hC _))).trans (completedCount_fits C b ω)
      · intro i hi hi'
        apply ite_eq_right
        exact fun h => hi' (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,Nat.lt_succ_of_le (le_completedCount hC h)⟩)
    have hWk : Z (ω k)^2 ≤ W ω := single_le_sum (f := fun i => Z (ω i)^2)
      (fun _ _ => sq_nonneg _) (mem_Ico.mpr ⟨hj,Nat.lt_succ_of_le hm⟩)
    rw [sum_Ico_eq_sub _ (by omega : j ≤ k+1),sum_range_succ] at hT
    change ((∑ i ∈ range k, Z (ω i)) - _)^2 ≤ 2 * (T ω ^ 2 + W ω)
    rw [hT]
    nlinarith only [hWk,sq_nonneg ((∑ i ∈ range k, Z (ω i)) + 2*Z (ω k) -
      (∑ i ∈ range j, Z (ω i)))]

end ThresholdHC.SharpConstants
end

/-!
# A finite lower bound on the clipped completed average

A deterministic sum supplies the comparison second moment. Its fourth
moment controls both clipping and the loss on atypical completion counts.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory Finset

private theorem window_path {u v e m b k δ : ℝ} (hb : 0 < b) (hd : 0 < δ)
    (he : 0 ≤ e) (hclip : 4*b ≤ δ*m^2) (bad : Prop) [Decidable bad]
    (hgood : ¬bad → 0 ≤ k ∧ k ≤ m ∧ (k*v-u)^2 ≤ e) :
    u^2 ≤ (1+δ)*m^2 * (max 0 (min 1 (v+1/2)) - 1/2)^2 +
      (1+1/δ)*e + δ/b*u^4 + b/δ*(if bad then 1 else 0) := by
  let R := (max 0 (min 1 (v+1/2)) - 1/2)^2
  have h1 : 0 ≤ (1+δ)*m^2*R := mul_nonneg (by positivity) (sq_nonneg _)
  have h2 : 0 ≤ (1+1/δ)*e := by positivity
  have h3 : 0 ≤ δ/b*u^4 := by positivity
  have h4 : 0 ≤ b/δ*(if bad then 1 else 0) := by split <;> positivity
  change u^2 ≤ (1+δ)*m^2 * R + _ + _ + _
  by_cases hu : u^2 ≤ b/δ
  · by_cases h : bad
    · rw [ite_eq_left h,mul_one]
      linarith
    obtain ⟨hk,hm,hv⟩ := hgood h
    have hu' : u^2 ≤ m^2/4 := hu.trans ((div_le_iff₀ hd).mpr (by linarith))
    by_cases hw : 0 ≤ v+1/2 ∧ v+1/2 ≤ 1
    · have hR : R = v^2 := by
        unfold R
        rw [min_eq_right hw.2,max_eq_right hw.1]
        ring
      have hY : u^2 ≤ (1+δ)*(k*v)^2+(1+1/δ)*e := by
        apply le_of_mul_le_mul_left _ hd
        rw [mul_add]
        have hx : δ*((1+1/δ)*e) = (δ+1)*e := by field_simp
        linarith only [hx,sq_nonneg ((1+δ)*(k*v)-u),mul_le_mul_of_nonneg_left hv
          (by positivity : 0 ≤ δ+1)]
      have hm' : (1+δ)*(k*v)^2 ≤ (1+δ)*m^2 * R := by
        rw [hR,mul_pow,←mul_assoc]
        gcongr
      linarith
    · have hR : R = 1/4 := by
        unfold R
        rcases lt_or_ge (v+1/2) 0 with hv'|hv'
        · rw [max_eq_left ((min_le_right _ _).trans hv'.le)]
          norm_num
        · rw [min_eq_left (le_of_not_ge (fun h => hw ⟨hv',h⟩)),max_eq_right zero_le_one]
          norm_num
      rw [hR]
      linarith only [hu',h2,h3,h4,mul_nonneg hd.le (sq_nonneg m)]
  · have hh : 1 ≤ δ/b*u^2 := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hb]
      linarith only [(div_lt_iff₀ hd).mp (lt_of_not_ge hu)]
    have hi := mul_le_mul_of_nonneg_right hh (sq_nonneg u)
    linarith

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
local notation "𝓟" => Measure.infinitePi (fun _ : ℕ => μ)

theorem budget_lower_finite {C Z : A → ℝ}
    (hC : ∀ x, 1 ≤ C x) (hc : Measurable C) (hz : Measurable Z)
    (hc2 : Integrable (fun x => C x ^ 2) μ) (hz2 : MemLp Z 2 μ)
    (hz4 : Integrable (fun x => Z x ^ 4) μ) (h0 : (∫ x, Z x ∂μ) = 0)
    {b j m : ℕ} (hb : 0 < b) (hj : j * (∫ x, C x ∂μ) < b)
    (hm : (b:ℝ) < m * (∫ x, C x ∂μ)) (hjm : j ≤ m)
    {δ : ℝ} (hd : 0 < δ) (hclip : 4*(b:ℝ) ≤ δ*m^2) :
    let K := completedCount C b
    let avg := fun ω => (∑ i ∈ range (K ω), Z (ω i)) / (K ω : ℝ)
    let L := fun ω => (max 0 (min 1 (avg ω + 1/2)) - 1/2)^2
    let v := variance Z μ
    let c := ∫ x, C x ∂μ
    let W := ∫ x, C x ^ 2 ∂μ
    let V := ∫ x, Z x ^ 4 ∂μ
    j*v ≤ (1+δ)*(m:ℝ)^2 * (∫ ω, L ω ∂𝓟) + (1+1/δ)*(4*((m:ℝ)+1-j)*v) +
      δ/b*(j*V + 3*(j*v)^2) + b/δ*(j*W / (b - j*c)^2 + m*W / (m*c-b)^2) := by
  intro K avg L v c W V
  have hb' : (0:ℝ) < b := by positivity
  let U (ω : ℕ → A) := ∑ i ∈ range j, Z (ω i)
  let Bad := {ω | K ω < j ∨ m < K ω}
  let I := Bad.indicator (1 : (ℕ → A) → ℝ)
  have hk : Measurable K :=
    measurable_to_countable' (fun k => completedCount_cell_measurable hC hc b k)
  have hbad : MeasurableSet Bad :=
    (measurableSet_lt hk measurable_const).union (measurableSet_lt measurable_const hk)
  have hi : Integrable I 𝓟 := (integrable_const _).indicator hbad
  have hI : (∫ ω, I ω ∂𝓟) ≤ j*W / (b - j*c)^2 + m*W / (m*c-b)^2 := by
    unfold I
    rw [integral_indicator_one hbad]
    exact budget_bad_count μ C hc hC hc2 j m b hj hm
  obtain ⟨hu,hu4,hv,hv4⟩ := budget_sum_moments μ Z hz hz2 hz4 h0 j
  change Integrable (fun ω => U ω ^ 2) 𝓟 at hu
  change Integrable (fun ω => U ω ^ 4) 𝓟 at hu4
  change (∫ ω, U ω ^ 2 ∂𝓟) = j*v at hv
  change (∫ ω, U ω ^ 4 ∂𝓟) ≤ j*V + 3*(j*v)^2 at hv4
  obtain ⟨E,hE,hE0,hE',hpath⟩ := budget_window hC hc hz hz2 h0 b j m hjm
  have hL : Integrable L 𝓟 := by
    refine Integrable.of_mem_Icc 0 1 (measurable_completed_loss hc hz hC b (1/2)).aemeasurable
      (ae_of_all _ fun ω => ⟨sq_nonneg _,?_⟩)
    unfold L
    have hh : max 0 (min 1 (avg ω + 1/2)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith [le_max_left 0 (min 1 (avg ω+1/2))]
  have h₁ := hL.const_mul ((1+δ)*(m:ℝ)^2)
  have h₂ := hE.const_mul (1+1/δ)
  have h₃ := hu4.const_mul (δ/b)
  have h₄ := hi.const_mul (b/δ)
  have h₁₂ : Integrable (fun ω => (1+δ)*(m:ℝ)^2 * L ω + (1+1/δ)*E ω) 𝓟 := h₁.add h₂
  have h₁₂₃ : Integrable (fun ω => (1+δ)*(m:ℝ)^2 * L ω + (1+1/δ)*E ω + δ/b*U ω^4) 𝓟 :=
    h₁₂.add h₃
  rw [← hv]
  have hleft := integral_mono hu (h₁₂₃.add h₄)
  have hpath' (ω : ℕ → A) : U ω ^ 2 ≤ (1+δ)*(m:ℝ)^2 * L ω +
      (1+1/δ)*E ω + δ/b*U ω^4 + b/δ*I ω := by
    have he : I ω = if K ω < j ∨ m < K ω then 1 else 0 := by
      by_cases h : K ω < j ∨ m < K ω <;> simp [I,Bad,h]
    rw [he]
    refine window_path (k := K ω) hb' hd (hE0 ω) hclip _ ?_
    intro h
    push Not at h
    refine ⟨by positivity,by exact_mod_cast h.2,?_⟩
    have hh : (K ω:ℝ) * avg ω = ∑ i ∈ range (K ω), Z (ω i) := by
      unfold avg
      by_cases hK : K ω = 0
      · simp [hK]
      · exact mul_div_cancel₀ _ (by exact_mod_cast hK)
    rw [hh]
    exact hpath ω h.1 h.2
  apply (hleft hpath').trans
  simp only [Pi.add_apply]
  rw [integral_add h₁₂₃ h₄,integral_add h₁₂ h₃,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [hv]
  exact add_le_add (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left hE' (by positivity : 0 ≤ 1+1/δ)) _)
    (mul_le_mul_of_nonneg_left hv4 (by positivity))) (mul_le_mul_of_nonneg_left hI (by positivity))

end ThresholdHC.SharpConstants
end

/-!
# Sharp lower transfer for a triangular array of centered calls

The two deterministic endpoints of the comparison window are proportional
to the budget divided by the diverging moment scale. First choose a small
coefficient for the fourth-moment error, then choose a narrower window.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

private theorem window_choice {a d L : ℝ} (ha : 0 < a) (hL : L < d*a) :
    ∃ δ x y : ℝ, 0 < δ ∧ 0 < x ∧ 0 < y ∧ x*a < 1 ∧ 1 < y*a ∧
      (1+δ)*y^2*L + (1+1/δ)*(4*(y-x)*d) + δ*(3*(x*d)^2) < x*d := by
  let r := 1/a
  have hr : 0 < r := by unfold r; positivity
  have hra : r*a = 1 := one_div_mul_cancel ha.ne'
  have h : r^2 * L < r*d := by
    have hh := mul_lt_mul_of_pos_left hL (sq_pos_of_pos hr)
    linarith only [hh,congrArg (fun u => u*(r*d)) hra]
  let F (δ : ℝ) := (1+δ)*r^2*L + δ*(3*(r*d)^2)
  have hc : ContinuousAt F 0 := by unfold F;fun_prop
  have hf : F 0 < r*d := by simpa [F] using h
  obtain ⟨δ,hδ,hd⟩ := ((hc.continuousWithinAt (s := Set.Ioi (0:ℝ))).eventually
    (gt_mem_nhds hf) |>.and self_mem_nhdsWithin).exists
  change 0 < δ at hd
  let G (t : ℝ) := (1+δ)*(r+t)^2*L + (1+1/δ)*(4*((r+t)-(r-t))*d) +
    δ*(3*((r-t)*d)^2) - (r-t)*d
  have hg : ContinuousAt G 0 := by unfold G;fun_prop
  have hg' : G 0 < 0 := by simpa [G,F] using sub_neg.mpr (show F δ < r*d from hδ)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), G t < 0 ∧ t < r ∧ 0 < t :=
    ((hg.continuousWithinAt (s := Set.Ioi (0:ℝ))).eventually (gt_mem_nhds hg')).and
      (Eventually.and (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t < r)
        self_mem_nhdsWithin)
  obtain ⟨t,hg'',htr,ht⟩ := hev.exists
  exact ⟨δ,r-t,r+t,hd,sub_pos.mpr htr,by positivity,by nlinarith,by nlinarith,sub_neg.mp hg''⟩

theorem window_floor {ι : Type*} {l : Filter ι} (b : ι → ℕ) (s : ι → ℝ)
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i)
    (hs : Tendsto (fun i => s i / b i) l (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => (⌊x*b i/s i⌋₊:ℝ) * s i / b i) l (𝓝 x) := by
  have hl := (tendsto_const_nhds (x := x)).sub hs
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hgood] with i hi
    have hb : (0:ℝ) < b i := by exact_mod_cast hi.1
    have ht := (div_lt_iff₀ hi.2).mp (Nat.lt_floor_add_one (x*b i/s i))
    rw [le_div_iff₀ hb,sub_mul,div_mul_cancel₀ _ hb.ne']
    linarith
  · filter_upwards [hgood] with i hi
    have hb : (0:ℝ) < b i := by exact_mod_cast hi.1
    have hp := hi.2
    exact (div_le_iff₀ hb).mpr ((le_div_iff₀ hp).mp (Nat.floor_le (by positivity)))

theorem window_scale {ι : Type*} {l : Filter ι} (b : ι → ℕ) (s : ι → ℝ)
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i)
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0)) :
    Tendsto (fun i => s i / b i) l (𝓝 0) := by
  have hu := hs.sqrt
  rw [Real.sqrt_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hgood] with i hi
    exact div_nonneg hi.2.le (Nat.cast_nonneg _)
  · filter_upwards [hgood] with i hi
    have hb : (1:ℝ) ≤ b i := by exact_mod_cast hi.1
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith)


/-- The matching lower estimate for the actual clipped average when the
test law centers each one-call score. There is no conditional symmetry
assumption, and the cost may depend on the score. -/
theorem budget_triangular_lower {A : Type*} [MeasurableSpace A] {ι : Type*} {l : Filter ι}
    (P : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)]
    (b : ι → ℕ) (s : ι → ℝ) (C Z : ι → A → ℝ)
    (hgood : ∀ᶠ i in l, 0 < b i ∧ 0 < s i ∧ (∀ x, 1 ≤ C i x) ∧
      Measurable (C i) ∧ Measurable (Z i) ∧ Integrable (fun x => C i x ^ 2) (P i) ∧
      MemLp (Z i) 2 (P i) ∧ Integrable (fun x => Z i x ^ 4) (P i) ∧
      (∫ x, Z i x ∂P i) = 0)
    {a d : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun i => (∫ x, C i x ∂P i) / s i) l (𝓝 a))
    (hv : Tendsto (fun i => variance (Z i) (P i) / s i) l (𝓝 d))
    (hC2 : Tendsto (fun i => (∫ x, C i x ^ 2 ∂P i) / (b i * s i)) l (𝓝 0))
    (hZ4 : Tendsto (fun i => (∫ x, Z i x ^ 4 ∂P i) / (b i * s i)) l (𝓝 0))
    (hs : Tendsto (fun i => s i ^ 2 / b i) l (𝓝 0))
    {L : ℝ} (hL : L < d*a) :
    ∀ᶠ i in l,
      let K := completedCount (C i) (b i)
      let avg := fun ω => (∑ j ∈ range (K ω), Z i (ω j)) / (K ω : ℝ)
      L < b i * (∫ ω, (max 0 (min 1 (avg ω + 1/2)) - 1/2) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => P i)) / s i ^ 2 := by
  obtain ⟨δ,x,y,hd,hx,hy,hx',hy',hmain⟩ := window_choice ha hL
  let j (i : ι) := ⌊x*b i/s i⌋₊
  let m (i : ι) := ⌊y*b i/s i⌋₊
  have hg : ∀ᶠ i in l, 0 < b i ∧ 0 < s i := hgood.mono (fun _ h => ⟨h.1,h.2.1⟩)
  have ht := window_scale b s hg hs
  have hX : Tendsto (fun i => (j i:ℝ)*s i/b i) l (𝓝 x) := window_floor b s hg ht hx
  have hY : Tendsto (fun i => (m i:ℝ)*s i/b i) l (𝓝 y) := window_floor b s hg ht hy
  have hJ := hX.mul hc
  have hM := hY.mul hc
  have hclip := ((hs.const_mul 4).sub ((hY.pow 2).const_mul δ)).eventually
    (gt_mem_nhds (show 4*(0:ℝ) - δ*y^2 < 0 by rw [mul_zero,zero_sub];exact neg_neg_of_pos (by positivity)))
  have hb₁ := (hX.mul hC2).div (((hJ.const_sub 1).pow 2)) (pow_ne_zero _ (sub_pos.mpr hx').ne')
  have hb₂ := (hY.mul hC2).div (((hM.sub_const 1).pow 2)) (pow_ne_zero _ (sub_pos.mpr hy').ne')
  have h₁ := ((hY.pow 2).const_mul (1+δ)).mul_const L
  have h₂ := ((((hY.add ht).sub hX).const_mul 4).mul hv).const_mul (1+1/δ)
  have h₃ := ((hX.mul hZ4).add (((hX.mul hv).pow 2).const_mul 3)).const_mul δ
  have h₄ := (hb₁.add hb₂).const_mul (1/δ)
  have hlim := ((((h₁.add h₂).add h₃).add h₄).sub (hX.mul hv))
  simp only [mul_zero,add_zero,zero_add,zero_div] at hlim
  filter_upwards [hgood,hJ.eventually (gt_mem_nhds hx'),hM.eventually (lt_mem_nhds hy'),
    hclip,hlim.eventually (gt_mem_nhds (sub_neg.mpr hmain))] with i hi hj hm hclip' hlim'
  obtain ⟨hb,hs',hC,hmC,hmZ,hc₂,hz₂,hz₄,hzero⟩ := hi
  have hb' : (0:ℝ) < b i := by exact_mod_cast hb
  have he (k : ℕ) (c : ℝ) : (k:ℝ)*s i/b i*(c/s i) = k*c/b i := by field_simp
  rw [he,div_lt_iff₀ hb',one_mul] at hj
  rw [he,lt_div_iff₀ hb',one_mul] at hm
  have hjm : j i ≤ m i := by
    have hxy : x ≤ y := le_of_mul_le_mul_right (hx'.trans hy').le ha
    apply Nat.floor_mono
    gcongr
  have hc' : 4*(b i:ℝ) ≤ δ*(m i:ℝ)^2 := by
    have hh := sub_neg.mp hclip'
    field_simp at hh
    exact hh.le
  have h := budget_lower_finite hC hmC hmZ hc₂ hz₂ hz₄ hzero hb hj hm hjm hd hc'
  apply lt_of_not_ge
  intro hlow
  exact (sub_neg.mp hlim').not_ge (budget_normalize hb' hd hs' h hlow hj hm)

end ThresholdHC.SharpConstants
end
