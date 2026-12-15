import ThresholdHC.SharpConstants.AdaptBayes
import ThresholdHC.SharpConstants.AdaptLikelihood
import ThresholdHC.SharpConstants.Information

/-!
# Adaptive Fisher information from the information of each next flip

The likelihood is the product over labels before multiplying by the
seed weight. Subtracting a constant price per read from the squared
score gives an unnormalized supermartingale on the sampling tree.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset Filter
open scoped Topology

private theorem adapt_score_step (p l r ν : ℝ → ℝ) (t I T : ℝ)
    (hp : 0 < p t) (hd : DifferentiableAt ℝ p t) (hdν : DifferentiableAt ℝ ν t)
    (hν : |ν t| < 1) (hf : (deriv ν t)^2/(1-(ν t)^2) ≤ I)
    (hl : l =ᶠ[𝓝 t] fun y => p y * ((1-ν y)/2))
    (hr : r =ᶠ[𝓝 t] fun y => p y * ((1+ν y)/2)) :
    l t * ((deriv l t / l t)^2 - I*(T+1)) + r t * ((deriv r t / r t)^2 - I*(T+1)) ≤
      p t * ((deriv p t / p t)^2 - I*T) := by
  have ha : 0 < 1-ν t := by linarith [(abs_lt.mp hν).2]
  have hb : 0 < 1+ν t := by linarith [(abs_lt.mp hν).1]
  have dl := (hd.hasDerivAt.mul ((hdν.hasDerivAt.const_sub 1).div_const 2)).congr_of_eventuallyEq hl
  have dr := (hd.hasDerivAt.mul ((hdν.hasDerivAt.const_add 1).div_const 2)).congr_of_eventuallyEq hr
  have sl : deriv l t / l t = deriv p t/p t - deriv ν t/(1-ν t) := by
    rw [dl.deriv,hl.eq_of_nhds]
    field_simp
    ring
  have sr : deriv r t / r t = deriv p t/p t + deriv ν t/(1+ν t) := by
    rw [dr.deriv,hr.eq_of_nhds]
    field_simp
  rw [sl,sr,hl.eq_of_nhds,hr.eq_of_nhds]
  have he (u d : ℝ) :
      p t * ((1-ν t)/2) * ((u-d/(1-ν t))^2 - I*(T+1)) +
        p t * ((1+ν t)/2) * ((u+d/(1+ν t))^2 - I*(T+1)) =
      p t * (u^2 - I*T) + p t * (d^2/(1-(ν t)^2)-I) := by
    rw [show 1-(ν t)^2 = (1-ν t)*(1+ν t) by ring]
    field_simp
    ring
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hf))

variable {W L : Type*} [DecidableEq W] [DecidableEq L]
    {q : W → ℝ} {N K : W → L → ℕ} {b n k : L → ℕ} {c : ℝ} {s : Finset W}

theorem SamplingTree.counts_ok (tree : SamplingTree q N K b c n k s)
    (hk : k ≤ n) : ∀ w ∈ s, K w ≤ N w := by
  induction tree with
  | stop => simpa
  | @flip b n k c left right i disj _ _ ih₀ ih₁ =>
    have h₀ : k ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using Nat.le.step (hk i)
      · simpa [hj] using hk j
    have h₁ : update k i (k i+1) ≤ update n i (n i+1) := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using hk i
      · simpa [hj] using hk j
    intro w hw
    exact (mem_union.mp hw).elim (ih₀ h₀ w) (ih₁ h₁ w)
  | randomize _ _ _ _ _ ih₀ ih₁ =>
    intro w hw
    exact (mem_union.mp hw).elim (ih₀ hk w) (ih₁ hk w)

variable [Fintype W] [Fintype L]

private theorem adapt_update_sum (n : L → ℕ) (i : L) :
    (∑ j, (update n i (n i+1) j : ℝ)) = (∑ j, (n j:ℝ)) + 1 := by
  have h : (∑ j, update n i (n i+1) j) = (∑ j, n j) + 1 := by
    rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase]
    have := add_sum_erase univ n (mem_univ i)
    omega
  exact_mod_cast h

/-- The expected squared score is at most the price I times the
expected work. A seed with zero mass needs no logarithmic derivative. -/
theorem SamplingTree.adapt_score_bound (tree : SamplingTree q N K b 1 0 0 univ)
    (P : ℝ → (L → ℕ) → (L → ℕ) → ℝ) (t I : ℝ)
    (hroot : ∀ y, P y 0 0 = 1)
    (hpos : ∀ n k, k ≤ n → 0 < P t n k)
    (hd : ∀ n k, k ≤ n → DifferentiableAt ℝ (fun y => P y n k) t)
    (hflip : ∀ n k, k ≤ n → ∀ i : L, ∃ ν : ℝ → ℝ,
      DifferentiableAt ℝ ν t ∧ |ν t| < 1 ∧ (deriv ν t)^2/(1-(ν t)^2) ≤ I ∧
      (∀ᶠ y in 𝓝 t, P y (update n i (n i+1)) k = P y n k*((1-ν y)/2)) ∧
      (∀ᶠ y in 𝓝 t, P y (update n i (n i+1)) (update k i (k i+1)) = P y n k*((1+ν y)/2))) :
    let p := fun y w => q w * P y (N w) (K w)
    let S := fun w => deriv (fun y => P y (N w) (K w)) t / P t (N w) (K w)
    (∀ w, HasDerivAt (fun y => p y w) (p t w * S w) t) ∧
      (∑ w, p t w * (S w)^2) ≤ I * ∑ w, p t w * ∑ i, (N w i:ℝ) := by
  intro p S
  constructor
  · intro w
    have hk := tree.counts_ok le_rfl w (mem_univ _)
    refine ((hd _ _ hk).hasDerivAt.const_mul (q w)).congr_deriv ?_
    unfold p S
    field_simp [(hpos _ _ hk).ne']
  let g (n k : L → ℕ) :=
    P t n k * ((deriv (fun y => P y n k) t / P t n k)^2 - I*(∑ i, (n i:ℝ)))
  have hg : g 0 0 = 0 := by simp [g,hroot]
  have hh : (∑ w, q w * g (N w) (K w)) ≤ 0 := by
    rw [← hg, ← one_mul (g 0 0)]
    apply tree.expectation_le zero_le_one le_rfl g (fun _ => g) (fun _ _ _ _ => le_rfl)
    intro _ n k hk i
    obtain ⟨ν,hν,hν',hf,hl,hr⟩ := hflip n k hk i
    unfold g
    rw [adapt_update_sum]
    exact adapt_score_step (fun y => P y n k)
      (fun y => P y (update n i (n i+1)) k)
      (fun y => P y (update n i (n i+1)) (update k i (k i+1)))
      ν t I _ (hpos _ _ hk) (hd _ _ hk) hν hν' hf hl hr
  rw [← sub_nonpos,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) hh
  unfold g p S
  ring

end ThresholdHC.SharpConstants
end

/-!
# Local risk bound for arbitrary finite adaptive trees

The path uses b = t and x = a - L t. At a node only the chosen label
changes its word, so the two tree likelihoods are obtained by multiplying
the parent likelihood by the two posterior predictive probabilities.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open Function Finset Filter Real MeasureTheory
open Set (Icc Ioo)
open scoped Topology

variable {W J : Type*} [DecidableEq W] [DecidableEq J] [Fintype W] [Fintype J]
    {q : W → ℝ} {N K : W → J → ℕ} {b : J → ℕ}

theorem SamplingTree.adapt_prob (tree : SamplingTree q N K b 1 0 0 univ)
    {x b : ℝ} (hx : 0 < x) (hx' : x < 1) (hb : |b| < 1) :
    (∀ w, 0 ≤ q w*∏ j, adaptWord x b (N w j) (K w j)) ∧
    ∑ w, (q w*∏ j, adaptWord x b (N w j) (K w j)) = 1 := by
  constructor
  · intro w
    exact mul_nonneg (tree.seed_nonneg zero_le_one w (mem_univ w))
      (prod_nonneg fun j _ => (adaptWord_pos hx hx' hb (tree.counts_ok le_rfl w (mem_univ w) j)).le)
  · apply tree.normalized (adaptWord x b) (adaptWord_zero _ _)
    intro n k hk
    rw [adaptWord_left hx hx' hb hk,adaptWord_right hx hx' hb hk]
    ring

private theorem adapt_prod_step {x b : ℝ} (n k : J → ℕ) (i : J) (y : ℕ) {p : ℝ}
    (h : adaptWord x b (n i+1) y = adaptWord x b (n i) (k i) * p) :
    (∏ j, adaptWord x b (update n i (n i+1) j) (update k i y j)) =
    (∏ j, adaptWord x b (n j) (k j))*p := by
  rw [← mul_prod_erase Finset.univ _ (Finset.mem_univ i), update_self, update_self,h,
    ← mul_prod_erase Finset.univ (fun j => adaptWord x b (n j) (k j)) (Finset.mem_univ i)]
  rw [mul_right_comm _ p]
  congr 2
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

theorem SamplingTree.adapt_fisher (tree : SamplingTree q N K b 1 0 0 univ)
    (a L κ t : ℝ) (hx : 0 < a-L*t) (hx' : a-L*t < 1) (hb : |t| < 1)
    (hf : ∀ s, adaptFisher (a-L*t) t L s ≤ κ) :
    let P := fun (y : ℝ) (n k : J → ℕ) => ∏ j, adaptWord (a-L*y) y (n j) (k j)
    let p := fun y w => q w * P y (N w) (K w)
    let S := fun w => deriv (fun y => P y (N w) (K w)) t / P t (N w) (K w)
    (∀ w, HasDerivAt (fun y => p y w) (p t w * S w) t) ∧
      (∑ w, p t w * (S w)^2) ≤ (a-L*t)^2 * κ * ∑ w, p t w * ∑ i, (N w i:ℝ) := by
  intro P p S
  have dx : HasDerivAt (fun y => a-L*y) (-L) t := by
    simpa using (((hasDerivAt_id' t).const_mul L).const_sub a)
  have db := hasDerivAt_id' t
  refine tree.adapt_score_bound P t ((a-L*t)^2*κ) (by simp [P]) ?_ ?_ ?_
  · intro n k hk
    exact prod_pos fun i _ => adaptWord_pos hx hx' hb (hk i)
  · intro n k _
    unfold P
    fun_prop
  · intro n k hk i
    let s : ℤ := 2*(k i:ℤ)-n i
    let ν := fun y => (a-L*y)*adaptPosterior (a-L*y) y s
    obtain ⟨hd,hν,he⟩ := adaptFisher_deriv dx db hx hx' hb s
    have hu : ∀ᶠ y in 𝓝 t, 0 < a-L*y ∧ a-L*y < 1 ∧ |y| < 1 :=
      (dx.continuousAt.eventually (lt_mem_nhds hx)).and
        ((dx.continuousAt.eventually (gt_mem_nhds hx')).and
          (db.continuousAt.abs.eventually (gt_mem_nhds hb)))
    refine ⟨ν,hd,hν,he.le.trans (mul_le_mul_of_nonneg_left (hf _) (sq_nonneg _)),?_,?_⟩
    · filter_upwards [hu] with y hy
      have h := adapt_prod_step n k i (k i) (adaptWord_left hy.1 hy.2.1 hy.2.2 (hk i))
      rw [update_eq_self] at h
      exact h
    · filter_upwards [hu] with y hy
      exact adapt_prod_step n k i (k i+1) (adaptWord_right hy.1 hy.2.1 hy.2.2 (hk i))

theorem SamplingTree.adapt_finite (tree : SamplingTree q N K b 1 0 0 Finset.univ)
    (X : W → ℝ) (a L κ z u B : ℝ) (hu : 0 < u) (hk : 0 ≤ κ) (hB : 0 ≤ B)
    (hx : ∀ t ∈ Ioo (z-u) (z+u), 0 < a-L*t ∧ a-L*t < 1 ∧ |t| < 1)
    (hf : ∀ t ∈ Ioo (z-u) (z+u), ∀ s, adaptFisher (a-L*t) t L s ≤ κ)
    (hw : ∀ t ∈ Ioo (z-u) (z+u),
      (∑ w, (q w*∏ j, adaptWord (a-L*t) t (N w j) (K w j)) * ∑ i, (N w i:ℝ)) ≤ B) :
    1/(4*(B*κ*(a-L*z+|L| *u)^2+π^2/u^2)) ≤ ∫ t in Icc (z-u) (z+u),
      (∑ w, (q w*∏ j, adaptWord (a-L*t) t (N w j) (K w j)) * (X w - (1+t)/2)^2) *
        (cos (π/(2*u)*(t-z))^2/u) := by
  let P := fun (y : ℝ) (n k : J → ℕ) => ∏ j, adaptWord (a-L*y) y (n j) (k j)
  let p := fun y w => q w * P y (N w) (K w)
  let S := fun (t : ℝ) w => deriv (fun y => P y (N w) (K w)) t / P t (N w) (K w)
  have hp (t : ℝ) (ht : t ∈ Ioo (z-u) (z+u)) :=
    tree.adapt_prob (hx t ht).1 (hx t ht).2.1 (hx t ht).2.2
  have hd (t : ℝ) (ht : t ∈ Ioo (z-u) (z+u)) :=
    tree.adapt_fisher a L κ t (hx t ht).1 (hx t ht).2.1 (hx t ht).2.2 (hf t ht)
  refine adapt_vanTrees_finite p S X z u _ hu (by positivity)
    (fun w => Continuous.continuousOn (by unfold p P; fun_prop))
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2) (fun t ht => (hd t ht).1) ?_
  intro t ht
  have he : a-L*t ≤ a-L*z + |L| * u := by
    have h : |z-t| ≤ u := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have h' := (le_abs_self (L*(z-t))).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg L) : |L*(z-t)| ≤ |L| * u)
    linarith
  apply (hd t ht).2.trans
  refine (mul_le_mul_of_nonneg_left (hw t ht) (by positivity : 0 ≤ (a-L*t)^2*κ)).trans ?_
  rw [mul_comm _ B,mul_comm ((a-L*t)^2) κ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx t ht).1.le he _) (by positivity)

end ThresholdHC.SharpConstants
end
