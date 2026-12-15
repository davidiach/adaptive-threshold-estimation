import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import ThresholdHC.SharpConstants.Experiments
import ThresholdHC.SharpConstants.Information
import ThresholdHC.SharpConstants.Inspection
import ThresholdHC.SharpConstants.Modulus
import ThresholdHC.SharpConstants.TreeDual

/-!
# Information after conditioning on a continuous external seed

For each value of the seed the tilt has a differentiable mean and a
quadratic score inequality. Integrating gives the same inequality with
the unconditional work and risk. Only the conditional first and second
moments require an integrable envelope on the tilt interval.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Filter
open scoped Topology

theorem seed_vanTrees {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (F D V W : ℝ → Ω → ℝ) (M : Ω → ℝ)
    {u δ J B R : ℝ} (hu : 0 < u) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hM : Integrable M ν)
    (hint : ∀ t ∈ Ioo (-(2*u)) (2*u),
      Integrable (F t) ν ∧ AEStronglyMeasurable (D t) ν ∧
      Integrable (V t) ν ∧ Integrable (W t) ν ∧
      (∫ x, V t x ∂ν) ≤ R ∧ (∫ x, W t x ∂ν) ≤ B)
    (hcond : ∀ x, ∀ t ∈ Ioo (-(2*u)) (2*u),
      HasDerivAt (fun y => F y x) (D t x - δ) t ∧
      V t x + J*W t x ≤ M x ∧
      ∀ a b c : ℝ, 2*a*b*D t x + 2*a*c*F t x ≤ a^2*V t x + b^2*(J*W t x) + c^2) :
    δ^2 / (J*B + π^2/u^2) ≤ R := by
  let S := Ioo (-(2*u)) (2*u)
  have hd (t) (ht : t ∈ S) :
      HasDerivAt (fun y => ∫ x, F y x ∂ν) ((∫ x, D t x ∂ν) - δ) t := by
    have hs : S ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have hb (x) (y) (hy : y ∈ S) : ‖D y x - δ‖ ≤ M x + |δ| := by
      obtain ⟨_,hm,hq⟩ := hcond x y hy
      have hh : |D y x| ≤ M x := by
        rw [abs_le]
        constructor <;> linarith only [hm, hq 1 1 0,hq 1 (-1) 0]
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add_left hh _)
    have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := fun y x => D y x - δ) hs
      (Eventually.mono hs (fun y hy => (hint y hy).1.aestronglyMeasurable)) (hint t ht).1
      ((hint t ht).2.1.sub aestronglyMeasurable_const)
      (ae_of_all _ hb) (hM.add (integrable_const |δ|))
      (ae_of_all _ fun x y hy => (hcond x y hy).1)
    have hi := hh.1.add (integrable_const δ)
    have ht' : Integrable (D t) ν := by simpa [Pi.add_def] using hi
    simpa [integral_sub ht' (integrable_const δ)] using hh.2
  apply vanTrees_bias u δ (J*B) R hu (by positivity)
    (fun t => ∫ x, F t x ∂ν) (fun t => (∫ x, D t x ∂ν) - δ)
  · exact fun t ht => (hd t ⟨by linarith [ht.1],by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  · exact fun t ht => hd t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  intro t ht a b c
  have ht' : t ∈ S := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hf,hd',hv,hw,hr,hb⟩ := hint t ht'
  have hi : Integrable (D t) ν := by
    refine hM.mono' hd' (ae_of_all ν fun x => ?_)
    obtain ⟨_,hm,hq⟩ := hcond x t ht'
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hm, hq 1 1 0,hq 1 (-1) 0]
  have hc := integral_mono (((hi.const_mul (2*a*b))).add (hf.const_mul (2*a*c)))
    (((hv.const_mul (a^2)).add ((hw.const_mul J).const_mul (b^2))).add (integrable_const (c^2)))
    (fun x => (hcond x t ht').2.2 a b c)
  simp only [Pi.add_apply] at hc
  rw [integral_add (hi.const_mul _) (hf.const_mul _),
    integral_add (f := fun x => a^2*V t x + b^2*(J*W t x)) ((hv.const_mul _).add ((hw.const_mul _).const_mul _)) (integrable_const _),
    integral_add (hv.const_mul _) ((hw.const_mul _).const_mul _)] at hc
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at hc
  rw [sub_add_cancel]
  exact hc.trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hJ) (sq_nonneg _))) _)

end ThresholdHC.SharpConstants
end

/-!
# Adaptive sampling after free inspection

Conditionally on the inspected gaps, each label has its own word law.
The seed weights and all interleavings stay unchanged.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset

variable {W L : Type*} [DecidableEq W] [DecidableEq L]
variable {q : W → ℝ} {N K : W → L → ℕ} {b : L → ℕ} {s : Finset W}

private theorem separate_family (p : L → ℕ → ℕ → ℝ) (a : Finset L) (i : L)
    (hi : i ∈ a) (n k : L → ℕ) (y : ℕ) :
    (∏ j ∈ a, p j (update n i (n i+1) j) (update k i y j)) =
      p i (n i+1) y * ∏ j ∈ a.erase i, p j (n j) (k j) := by
  rw [← mul_prod_erase a _ hi, update_self, update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  simp [(mem_erase.mp hj).1]

private theorem split_family (p : L → ℕ → ℕ → ℝ) (a : Finset L) (i : L)
    (hi : i ∈ a) (n k : L → ℕ) (hk : k ≤ n)
    (hp : ∀ i n k, k ≤ n → p i (n+1) k + p i (n+1) (k+1) = p i n k) :
    (∏ j ∈ a, p j (update n i (n i+1) j) (k j)) +
      (∏ j ∈ a, p j (update n i (n i+1) j) (update k i (k i+1) j)) =
    ∏ j ∈ a, p j (n j) (k j) := by
  have h₀ := separate_family p a i hi n k (k i)
  rw [update_eq_self] at h₀
  rw [h₀,separate_family p a i hi n k (k i+1), ← add_mul, hp i _ _ (hk i),mul_prod_erase a (fun j => p j (n j) (k j)) hi]

variable [Fintype L]

/-- Consistent label-specific word laws yield a normalized adaptive transcript. -/
theorem SamplingTree.normalized_family (tree : SamplingTree q N K b 1 0 0 s)
    (p : L → ℕ → ℕ → ℝ) (hr : ∀ i, p i 0 0 = 1)
    (hp : ∀ i n k, k ≤ n → p i (n+1) k + p i (n+1) (k+1) = p i n k) :
    (∑ w ∈ s, q w*∏ j, p j (N w j) (K w j)) = 1 := by
  have both (x : ℝ) : x * (∑ w ∈ s, q w*∏ j, p j (N w j) (K w j)) ≤ x := by
    let V := fun (_ n k : L → ℕ) => x*∏ j, p j (n j) (k j)
    have h := tree.expectation_le zero_le_one le_rfl (V 0) V
      (fun _ _ _ _ => le_rfl) (fun _ n k hk i => by
        dsimp only [V]
        rw [← mul_add,split_family p univ i (mem_univ i) n k hk hp])
    simp only [V, Pi.zero_apply,hr,prod_const_one,mul_one,one_mul] at h
    rw [mul_sum]
    simpa only [mul_left_comm x] using h
  linarith only [both 1,both (-1)]

/-- A one-coin superharmonic majorant controls expected payoff for that
label under an adaptive interleaving. Each other coin j has law `p j`. -/
theorem SamplingTree.label_bound_family (tree : SamplingTree q N K b 1 0 0 s)
    (i : L) (p : L → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ) (V : ℕ → ℕ → ℕ → ℝ)
    (hn : ∀ i n k, 0 ≤ p i n k)
    (hp : ∀ i n k, k ≤ n → p i (n+1) k + p i (n+1) (k+1) = p i n k)
    (hr : V (b i) 0 0 ≤ 0)
    (hstop : ∀ d n k, k ≤ n → g n k ≤ V d n k)
    (hflip : ∀ d n k, k ≤ n → V d (n+1) k + V d (n+1) (k+1) ≤ V (d+1) n k) :
    (∑ w ∈ s, q w*((∏ j ∈ univ.erase i, p j (N w j) (K w j))*g (N w i) (K w i))) ≤ 0 := by
  let P := fun (n k : L → ℕ) => ∏ j ∈ univ.erase i, p j (n j) (k j)
  have hP (n k : L → ℕ) : 0 ≤ P n k := prod_nonneg (fun _ _ => hn _ _ _)
  let F := fun (b n k : L → ℕ) => P n k*V (b i) (n i) (k i)
  apply (tree.expectation_le zero_le_one le_rfl (fun n k => P n k*g (n i) (k i)) F
    (fun d n k hk => mul_le_mul_of_nonneg_left (hstop _ _ _ (hk i)) (hP n k)) ?_).trans
  · rw [one_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hP 0 0) hr
  intro d n k hk j
  by_cases hj : j = i
  · subst j
    have e₀ : P (update n i (n i+1)) k = P n k := by
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1]
    have e₁ : P (update n i (n i+1)) (update k i (k i+1)) = P n k := by
      refine prod_congr rfl fun j hj => ?_
      simp [(mem_erase.mp hj).1]
    simp only [F,e₀,e₁,update_self,← mul_add]
    exact mul_le_mul_of_nonneg_left (hflip _ _ _ (hk i)) (hP n k)
  · have hs := split_family p (univ.erase i) j (mem_erase.mpr ⟨hj,mem_univ _⟩) n k hk hp
    simp only [F,P,update_of_ne (Ne.symm hj),← add_mul,hs,le_refl]

end ThresholdHC.SharpConstants
end

/-!
# Conditional transcript information with free gap inspection

Fix the exogenous seed, including all revealed gap values. The finite
policy may choose any label at each flip, with arbitrary revisits. A
different Dirac law is used at every label. The Fisher bound is in terms
of conditional expected work, so it remains valid after averaging over
a seed even when the conditional budgets are different.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped Topology
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

variable {h : Gap → ℝ} {H u : ℝ}

theorem oneCoinJ_dirac_le_four (d : Gap) (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (h₀ : ∀ d, 0 ≤ h d) (h₁ : ∀ d : Gap, (d:ℝ)*h d ≤ 1) :
    oneCoinJ (Measure.dirac d) h ≤ 4 := by
  refine oneCoinJ_le_four _ hm hb h₀ h₁ (integrable_dirac (by simp)) ?_ ?_
  · intro e
    exact le_add_of_nonneg_right (by positivity)
  · rw [integral_dirac,abs_of_nonneg (mul_nonneg d.property.1.le (h₀ d))]
    exact h₁ d

variable {W L : Type*} [DecidableEq W] [DecidableEq L] [Fintype W] [Fintype L]
    {q : W → ℝ} {N K : W → L → ℕ} {b : L → ℕ}

/-- The distinguished label is reset to fair sign. The other labels
retain their original tilted laws, with their own observed gaps. -/
private theorem SamplingTree.inspection_mixed_price (tree : SamplingTree q N K b 1 0 0 univ)
    (D : L → Gap) (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (h₀ : ∀ d, 0 ≤ h d) (h₁ : ∀ d : Gap, (d:ℝ)*h d ≤ 1)
    (i : L) (t : ℝ) (p : L → ℕ → ℕ → ℝ)
    (hn : ∀ j n k, 0 ≤ p j n k)
    (hadd : ∀ j n k, k ≤ n → p j (n+1) k + p j (n+1) (k+1) = p j n k)
    (hpos : ∀ n k, 0 < 1+t*wordPosterior (Measure.dirac (D i)) h n k)
    (htilt : ∀ n k, p i n k = wordProb (Measure.dirac (D i)) n k *
      (1+t*wordPosterior (Measure.dirac (D i)) h n k)) :
    let z := fun w => wordPosterior (Measure.dirac (D i)) h (N w i) (K w i)
    let Q := fun w => (q w*∏ j, p j (N w j) (K w j))/(1+t*z w)
    (∑ w, Q w*(z w)^2) ≤ 4 * ∑ w, Q w*(N w i:ℝ) := by
  intro z Q
  let μ := Measure.dirac (D i)
  let J := oneCoinJ μ h
  let r := wordReward μ h
  let m := wordProb μ
  let V := fun d n k => bellman r m J d n k - J*(n:ℝ)*m n k
  let g := fun n k => r n k - J*(n:ℝ)*m n k
  have hr : V (b i) 0 0 ≤ 0 := by simpa [V,r,m,J] using oneCoinJ_bellman μ hb (b i)
  have hstop (d n k : ℕ) (_ : k ≤ n) : g n k ≤ V d n k := by
    apply sub_le_sub_right
    cases d with
    | zero => exact le_rfl
    | succ d => exact le_max_left _ _
  have hflip (d n k : ℕ) (hk : k ≤ n) :
      V d (n+1) k + V d (n+1) (k+1) ≤ V (d+1) n k := by
    have hc : m (n+1) k + m (n+1) (k+1) = m n k := wordProb_children μ n k hk
    have he : bellman r m J d (n+1) k + bellman r m J d (n+1) (k+1) - J*m n k ≤
        bellman r m J (d+1) n k := le_max_right _ _
    unfold V
    push_cast
    linarith only [he,congrArg (fun x => J*((n:ℝ)+1)*x) hc]
  have hprice := tree.label_bound_family i p g V hn hadd hr hstop hflip
  have he (w : W) : Q w =
      q w*(∏ j ∈ univ.erase i, p j (N w j) (K w j))*m (N w i) (K w i) := by
    unfold Q z m μ
    rw [← mul_prod_erase univ _ (mem_univ i), htilt (N w i) (K w i)]
    field_simp [(hpos (N w i) (K w i)).ne']
  have hQ (w) : 0 ≤ Q w := div_nonneg
    (mul_nonneg (tree.seed_nonneg zero_le_one w (mem_univ w))
      (prod_nonneg fun j _ => hn j _ _)) (hpos _ _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (oneCoinJ_dirac_le_four (D i) hm hb h₀ h₁)
    (sum_nonneg fun w _ => mul_nonneg (hQ w) (Nat.cast_nonneg _)))
  apply sub_nonpos.mp
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_of_eq_of_le _ hprice
  refine sum_congr rfl fun w _ => ?_
  dsimp only [g,r,J,z,m]
  rw [he,wordReward_posterior μ hb]
  unfold m μ
  ring

/-- Derivative, Fisher bound and centering, conditional on any assignment
of revealed gaps to the labels of the experiment. -/
theorem SamplingTree.inspection_fisher (tree : SamplingTree q N K b 1 0 0 univ)
    (D : L → Gap) (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (h₀ : ∀ d, 0 ≤ h d) (h₁ : ∀ d : Gap, (d:ℝ)*h d ≤ 1)
    (huH : u*H < 1) (t : ℝ) (ht : t ∈ Ioo (-u) u) :
    let P := fun (y:ℝ) w => q w * ∏ i,
      wordLaw (Measure.dirac (D i)) (fun d => (1+y*h d)/2) (N w i) (K w i)
    let z := fun w i => wordPosterior (Measure.dirac (D i)) h (N w i) (K w i)
    let S := fun w => ∑ i, z w i/(1+t*z w i)
    (∀ w, 0 ≤ P t w) ∧ (∑ w, P t w) = 1 ∧
    (∀ w, HasDerivAt (fun y => P y w) (P t w * S w) t) ∧
    (∑ w, P t w*(S w)^2) ≤ 4/(1-u*H)^2 * ∑ w, P t w * (∑ i, (N w i:ℝ)) ∧
    (∑ w, P t w*S w) = 0 := by
  intro P z S
  let p := fun w => q w * ∏ i, wordProb (Measure.dirac (D i)) (N w i) (K w i)
  let law := fun (y : ℝ) i => wordLaw (Measure.dirac (D i)) (fun d => (1+y*h d)/2)
  have he (y : ℝ) (w : W) : p w*(∏ i, (1+y*z w i)) = P y w := by
    simp only [p,P,z,wordLaw_tilt _ hm hb,prod_mul_distrib,mul_assoc]
  have hadd (y : ℝ) (i : L) (n k : ℕ) (hk : k ≤ n) :
      law y i (n+1) k + law y i (n+1) (k+1) = law y i n k :=
    wordLaw_tilt_children _ hm hb y n k hk
  have norm (y : ℝ) : ∑ w, P y w = 1 :=
    tree.normalized_family (law y) (fun _ => wordLaw_tilt_root _ hm hb y) (hadd y)
  have hp (y : ℝ) (hy : y ∈ Ioo (-u) u) (i : L) (n k : ℕ) :
      0 < 1+y*wordPosterior (Measure.dirac (D i)) h n k :=
    (sub_pos.mpr huH).trans_le
      (tilt_factor_le (abs_lt.mpr hy).le (wordPosterior_bound _ hb _ _))
  have hn (i : L) (n k : ℕ) : 0 ≤ law t i n k := by
    rw [show law t i n k = _ from wordLaw_tilt (Measure.dirac (D i)) hm hb t n k]
    exact mul_nonneg (wordProb_nonneg _ _ _) (hp t ht i n k).le
  have hP (w : W) : 0 ≤ P t w := mul_nonneg (tree.seed_nonneg zero_le_one _ (mem_univ _))
    (prod_nonneg fun i _ => hn i _ _)
  have hf := transcript_fisher p z u (fun y hy w i => hp y hy i (N w i) (K w i))
    (fun y _ => by simp_rw [he]; exact norm y) t ht
  have hd (w : W) : HasDerivAt (fun y => P y w) (P t w * S w) t := by
    simpa only [he] using hf.1 w
  refine ⟨hP,norm t,hd,?_,?_⟩
  · have price (i : L) : (∑ w, P t w*((z w i)^2/(1+t*z w i)^2)) ≤
        4/(1-u*H)^2 * ∑ w, P t w*(N w i:ℝ) := by
      have h := oneCoin_information (fun w => P t w/(1+t*z w i)) (fun w => z w i)
        (fun w => (N w i:ℝ)) u H 4 t (abs_lt.mpr ht).le huH (by norm_num)
        (fun w => div_nonneg (hP w) (hp t ht i _ _).le)
        (fun w => wordPosterior_bound _ hb _ _) (fun _ => Nat.cast_nonneg _)
        (tree.inspection_mixed_price D hm hb h₀ h₁ i t (law t) hn (hadd t) (hp t ht i)
          (wordLaw_tilt _ hm hb t))
      have hpos (w) : 0 < 1+t*z w i := hp t ht i _ _
      simpa only [div_mul_cancel₀ _ (hpos _).ne'] using h
    have agg := sum_le_sum (s := univ) (fun i _ => price i)
    rw [sum_comm,← mul_sum,sum_comm (f := fun i w => P t w*(N w i:ℝ))] at agg
    simp only [← mul_sum] at agg
    have heq : (∑ w, P t w*(S w)^2) = ∑ w, P t w*∑ i, (z w i)^2/(1+t*z w i)^2 := by
      simpa only [he] using hf.2
    exact heq.trans_le agg
  · have hsum := HasDerivAt.fun_sum (u := univ) (fun w _ => hd w)
    have hmass : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 t] (fun y => ∑ w, P y w) :=
      Eventually.of_forall fun y => (norm y).symm
    exact (hsum.congr_of_eventuallyEq hmass).unique (hasDerivAt_const t 1)

end ThresholdHC.SharpConstants
end

/-!
# Revealed-gap trees and arbitrary external randomization

A seed can encode the entire gap sequence. Conditional on it a finite
tree may depend on all gaps, and only the finitely many labels it uses
need to be retained. The bound even allows arbitrary fixed assignments
of gaps to labels after the seed is drawn.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)

structure RevealedTree (cap : ℕ) where
  m : ℕ
  l : ℕ
  D : Fin l → Gap
  p : Fin m → ℝ
  X : Fin m → ℝ
  N : Fin m → Fin l → ℕ
  K : Fin m → Fin l → ℕ
  b : Fin l → ℕ
  tree : SamplingTree p N K b 1 0 0 univ
  clipped : ∀ w, X w ∈ Icc (0:ℝ) 1
  bound : ∀ w, (∑ i, (N w i:ℝ)) ≤ cap

namespace RevealedTree
variable {cap : ℕ} (T : RevealedTree cap)

def mass (f : Gap → ℝ) (w : Fin T.m) :=
  T.p w * ∏ i, wordLaw (Measure.dirac (T.D i)) f (T.N w i) (T.K w i)

def work (f : Gap → ℝ) := ∑ w, T.mass f w * (∑ i, (T.N w i:ℝ))

def risk (f : Gap → ℝ) (y : ℝ) := ∑ w, T.mass f w * (T.X w - y)^2

def bias (f : Gap → ℝ) (y : ℝ) := ∑ w, T.mass f w * (T.X w - y)

def cross (h : Gap → ℝ) (t y : ℝ) :=
  let z := fun w i => wordPosterior (Measure.dirac (T.D i)) h (T.N w i) (T.K w i)
  ∑ w, T.mass (fun d => (1+t*h d)/2) w * (∑ i, z w i/(1+t*z w i)) * (T.X w - y)

theorem conditional {h : Gap → ℝ} {H u δ : ℝ}
    (hm : Measurable h) (hb : ∀ d, |h d| ≤ H)
    (h₀ : ∀ d, 0 ≤ h d) (h₁ : ∀ d : Gap, (d:ℝ)*h d ≤ 1)
    (huH : u*H < 1) (t : ℝ) (ht : t ∈ Ioo (-u) u)
    (hy : 1/2+t*δ ∈ Icc (0:ℝ) 1) :
    let f := fun (r:ℝ) (d:Gap) => (1+r*h d)/2
    let y := fun (r:ℝ) => 1/2+r*δ
    let J := 4/(1-u*H)^2
    HasDerivAt (fun r => T.bias (f r) (y r)) (T.cross h t (y t) - δ) t ∧
    T.risk (f t) (y t) + J*T.work (f t) ≤ 1 + J*cap ∧
    ∀ a b c : ℝ, 2*a*b*T.cross h t (y t) + 2*a*c*T.bias (f t) (y t) ≤
      a^2*T.risk (f t) (y t) + b^2*(J*T.work (f t)) + c^2 := by
  intro f y J
  obtain ⟨hp,hs,hd,hi,hz⟩ := T.tree.inspection_fisher T.D hm hb h₀ h₁ huH t ht
  change (∑ w, T.mass (f t) w) = 1 at hs
  refine ⟨?_,?_,?_⟩
  · have de (w : Fin T.m) : HasDerivAt (fun r => T.X w - y r) (-δ) t := by
      simpa only [y,one_mul] using (((hasDerivAt_id' t).mul_const δ).const_add (1/2)).const_sub (T.X w)
    have hh := HasDerivAt.fun_sum (u := univ) (fun w _ => (hd w).mul (de w))
    convert hh using 1 <;> try rfl
    unfold cross
    rw [sum_add_distrib,← sum_mul]
    unfold mass at hs
    rw [hs,one_mul,sub_eq_add_neg]
    rfl
  · have hr : T.risk (f t) (y t) ≤ 1 := by
      refine le_trans (b := ∑ w, T.mass (f t) w) ?_ hs.le
      refine sum_le_sum fun w _ => mul_le_of_le_one_right (hp w) ?_
      have hx : |T.X w - y t| ≤ 1 := by
        unfold y
        rw [abs_le]
        constructor <;> linarith [(T.clipped w).1,(T.clipped w).2,hy.1,hy.2]
      exact (sq_le_sq.mpr (hx.trans (le_abs_self _))).trans (by norm_num)
    have hw : T.work (f t) ≤ cap := by
      have hh := sum_le_sum (s := univ) (fun w _ =>
        mul_le_mul_of_nonneg_left (T.bound w) (hp w))
      have hh' : T.work (f t) ≤ (∑ w, T.mass (f t) w) * cap := by
        rw [sum_mul]
        exact hh
      simpa [hs] using hh'
    exact add_le_add hr (mul_le_mul_of_nonneg_left hw (by unfold J; positivity))
  · exact score_quadratic _ (fun w => T.X w-y t) _ _ _ hp hs hz le_rfl hi

end RevealedTree

/-- Finite-prefix approximation with a gap-revealing seed. Integrability
and measurability here concern explicitly given finite sums. The tree
itself and its labels must be chosen without knowing the sign kernel. -/
def RevealedRisk (μ : Measure Gap) (B R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
    (cap : ℕ) (T : Ω → RevealedTree cap),
    (∀ g : Gap → ℝ, Measurable g → ∀ t y : ℝ,
      AEStronglyMeasurable (fun x => (T x).cross g t y) ν) ∧
    ∀ f : Gap → ℝ, Measurable f → (∀ d, f d ∈ Icc (0:ℝ) 1) →
      let θ := signMean μ f
      Integrable (fun x => (T x).bias f θ) ν ∧
      Integrable (fun x => (T x).risk f θ) ν ∧
      Integrable (fun x => (T x).work f) ν ∧
      (∫ x, (T x).risk f θ ∂ν) ≤ R + ε ∧ (∫ x, (T x).work f ∂ν) ≤ B

end ThresholdHC.SharpConstants
end

/-! # The free-inspection lower bound for arbitrary gap-revealing seeds -/
noncomputable section
namespace ThresholdHC.SharpConstants
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Topology
open ThresholdHC.Tier6 (Gap signMean)

variable (μ : Measure Gap) [IsProbabilityMeasure μ]

theorem RevealedRisk.lower {B R H u : ℝ} (hR : RevealedRisk μ B R) (hB : 0 ≤ B)
    (hH : 0 < H) (hu : 0 < u) (huH : 2*u*H < 1) :
    (cappedMoment μ H / 2)^2 / (4/(1-2*u*H)^2 * B + π^2/u^2) ≤ R := by
  let h (d : Gap) := min H (1/d.val)
  have hm : Measurable h := by unfold h; fun_prop
  have hn (d : Gap) : 0 ≤ h d := le_min hH.le (one_div_nonneg.mpr d.property.1.le)
  have hb (d : Gap) : |h d| ≤ H := by rw [abs_of_nonneg (hn d)]; exact min_le_left _ _
  have hd (d : Gap) : d.val * h d ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) d.property.1.le).trans_eq
      (by field_simp [d.property.1.ne'])
  let f (t : ℝ) (d : Gap) := (1+t*h d)/2
  let δ := cappedMoment μ H / 2
  let y (t : ℝ) := 1/2+t*δ
  have he (t : ℝ) : signMean μ (f t) = y t := tilt_sign_mean μ hm hb t
  have hf (t : ℝ) : Measurable (f t) := by unfold f; fun_prop
  have hq (t) (ht : t ∈ Ioo (-(2*u)) (2*u)) : ∀ d, f t d ∈ Icc (0:ℝ) 1 :=
    tilt_sign_valid hb huH (abs_lt.mpr ht).le
  let J := 4/(1-2*u*H)^2
  by_contra! hbad
  obtain ⟨r,hr,hr'⟩ := exists_between hbad
  obtain ⟨Ω,ms,ν,pr,cap,T,hD,hp⟩ := hR (r-R) (sub_pos.mpr hr)
  have hlim : δ^2 / (J*B + π^2/u^2) ≤ R + (r-R) := by
    refine seed_vanTrees ν (fun t x => (T x).bias (f t) (y t))
      (fun t x => (T x).cross h t (y t)) (fun t x => (T x).risk (f t) (y t))
      (fun t x => (T x).work (f t)) (fun _ => 1+J*cap) hu (by unfold J; positivity)
      hB (integrable_const _) ?_ ?_
    · intro t ht
      have hh := hp (f t) (hf t) (hq t ht)
      rw [he] at hh
      exact ⟨hh.1,hD _ hm t _,hh.2⟩
    · intro x t ht
      have hy : y t ∈ Icc (0:ℝ) 1 := by rw [← he]; exact signMean_mem μ (hf t) (hq t ht)
      exact (T x).conditional hm hb hn hd huH t ht hy
  rw [add_sub_cancel] at hlim
  exact hr'.not_ge hlim

/-- The gap law is arbitrary with finite inverse moment. Finite-horizon
approximations may use uncountable private randomness, and their work
constraint is averaged over that randomness. -/
theorem inspection_lower (hI : Integrable (fun d : Gap => (d:ℝ)⁻¹) μ) (r : ℝ → ℝ)
    (hr : ∀ᶠ B in atTop, RevealedRisk μ B (r B)) :
    ENNReal.ofReal (inspectMoment μ^2/16) ≤ liminf (fun B => ENNReal.ofReal (B*r B)) atTop := by
  have hi : Tendsto (cappedMoment μ) atTop (𝓝 (inspectMoment μ)) :=
    by simpa only [one_div,inspectMoment] using (cappedMoment_converges μ (by simpa only [one_div] using hI))
  have hu : Tendsto (fun H : ℝ => 1-2/H) atTop (𝓝 1) := by
    simpa using (tendsto_id.const_div_atTop (2:ℝ)).const_sub 1
  have hl := ((hi.div_const 2).pow 2).div
    ((tendsto_const_nhds (x := (4:ℝ))).div (hu.pow 2) (by norm_num)) (by norm_num)
  rw [show (inspectMoment μ / 2)^2 / (4 / 1^2) = inspectMoment μ^2/16 by ring] at hl
  apply le_of_tendsto (ENNReal.tendsto_ofReal hl)
  filter_upwards [eventually_gt_atTop (2:ℝ)] with H hH
  let u := 1/H^2
  let J := 4/(1-2/H)^2
  have hh : 0 < H := by linarith
  have hJ : 0 < J := by
    have := sub_pos.mpr ((div_lt_one hh).mpr hH)
    unfold J
    positivity
  have he : 2*u*H = 2/H := by unfold u; field_simp
  have h : Tendsto (fun B : ℝ => (cappedMoment μ H / 2)^2 / (J + (π^2/u^2)/B))
      atTop (𝓝 ((cappedMoment μ H / 2)^2 / J)) := by
    have hd := (tendsto_id.const_div_atTop (π^2/u^2)).const_add J
    rw [add_zero] at hd
    exact tendsto_const_nhds.div hd hJ.ne'
  change ENNReal.ofReal ((cappedMoment μ H / 2)^2 / J) ≤ _
  rw [← (ENNReal.tendsto_ofReal h).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hr] with B hB hR
  apply ENNReal.ofReal_le_ofReal
  have ht := hR.lower μ hB.le hh (show 0 < u by unfold u; positivity)
    (he.trans_lt ((div_lt_one hh).mpr hH))
  rw [he] at ht
  rw [show J + π^2/u^2/B = (J*B+π^2/u^2)/B by field_simp, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht hB.le

end ThresholdHC.SharpConstants
end
