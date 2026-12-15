import ThresholdHC.SharpConstants.SparseBellman
import ThresholdHC.SharpConstants.SparseLong
import ThresholdHC.SharpConstants.SparsePotential

/-! # The survival potential on arbitrary adaptive histories -/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

variable {e : ℝ} {J : ℕ}

private theorem survivor_cons (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (b : Bool)
    (w : List Bool) (T : Tape) :
    survivor e J b (w::T) = (1-e)*survivor e J b T +
      odds e*ticket J b w*((1-e)*survivor e J b T) := by
  change (1-e+e*ticket J b w)*survivor e J b T = _
  rw [odds_eq he]
  ring

private theorem inventory_cons (e : ℝ) (J : ℕ) (w : List Bool) (T : Tape) :
    inventory e J (w::T) = inventory e J T +
      odds e*(reserve (ticket J true w) + reserve (ticket J false w)) := by
  simp only [inventory,List.map_cons,List.sum_cons]
  ring

theorem inventory_nonneg (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (T : Tape) :
    0 ≤ inventory e J T := by
  induction T with
  | nil => simp [inventory]
  | cons w T h =>
    rw [inventory_cons]
    exact add_nonneg h (mul_nonneg (odds_pos he).le (add_nonneg
      (le_max_right _ _) (le_max_right _ _)))

private theorem front_label (e : ℝ) (J : ℕ) (T : Tape) (i : ℕ) :
    let U := T[i]?.getD [] :: T.eraseIdx i
    inventory e J U = inventory e J T ∧ ∀ b, survivor e J b U = survivor e J b T := by
  by_cases hi : i < T.length
  · rw [List.getElem?_eq_getElem hi,Option.getD_some]
    have h := List.getElem_cons_eraseIdx_perm hi
    constructor
    · exact congrArg (fun x : ℝ => odds e*x)
        ((h.map (fun w => reserve (ticket J true w) + reserve (ticket J false w))).sum_eq)
    · intro b
      exact (h.map (fun w => 1-e + e*ticket J b w)).prod_eq
  · rw [List.getElem?_eq_none (by omega),Option.getD_none,List.eraseIdx_of_length_le (by omega)]
    have hr : reserve 1 = 0 := by norm_num [reserve]
    simp [inventory,survivor,ticket,rareWord,word,hr,show 1-e+e=1 by ring]

private theorem front_flip (he : e ∈ Ioo (0:ℝ) (1/2)) (hJ : 0 < J)
    (w : List Bool) (T : Tape) :
    potentialAt e J (w::T) ≤
      (potentialAt e J ((true::w)::T) + potentialAt e J ((false::w)::T))/2 +
      (odds e/price J + 10*(odds e*2^J)^2)*
        ((survivor e J true (w::T) + survivor e J false (w::T))/2) := by
  have hp : 0 < 1-e := by linarith [he.2]
  simp only [potentialAt,inventory_cons,survivor_cons he]
  exact word_flip (mul_pos hp (survivor_pos he J true T)) (mul_pos hp (survivor_pos he J false T))
    (odds_pos he).le (inventory_nonneg he J T) hJ w

theorem potentialAt_flip (he : e ∈ Ioo (0:ℝ) (1/2)) (hJ : 0 < J) (T : Tape) (i : ℕ) :
    potentialAt e J T ≤
      (potentialAt e J (read T i true) + potentialAt e J (read T i false))/2 +
      (odds e/price J + 10*(odds e*2^J)^2)*weight e T := by
  obtain ⟨hi,hs⟩ := front_label e J T i
  have h := front_flip he hJ (T[i]?.getD []) (T.eraseIdx i)
  have heq : potentialAt e J (T[i]?.getD [] :: T.eraseIdx i) = potentialAt e J T := by
    unfold potentialAt
    rw [hi,hs,hs]
  rw [heq,hs,hs] at h
  have hp : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
  have ho := odds_pos he
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (survivor_le he J true T)
      (survivor_le he J false T)) (by norm_num)) (by positivity)))

theorem potentialAt_le (he : e ∈ Ioo (0:ℝ) (1/2)) (hJ : 0 < J) (T : Tape) :
    potentialAt e J T ≤ weight e T := by
  have ha := survivor_pos he J true T
  have hb := survivor_pos he J false T
  have hp : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
  have hi := inventory_nonneg he J T
  have h (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : capital a b ≤ (a+b)/2 := by
    unfold capital
    field_simp
    linarith only [sq_nonneg (a-b)]
  apply (sub_le_self (capital _ _) (by positivity)).trans
  exact (h _ _ ha hb).trans (div_le_div_of_nonneg_right
    (add_le_add (survivor_le he J true T) (survivor_le he J false T)) (by norm_num))

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Sharp gain from a fixed expected budget in the sparse regime

The lower risk proof uses a deterministic inventory of live unanimous
words. Revealing the coin type after J+1 steps makes the inventory pay for
the change in the harmonic mean of the two remaining likelihoods. Before
then the excess price is quadratic in the odds at the reveal threshold.

A discounted fair-common subexperiment transfers the bound directly to the
true common bias. Its discount costs at most twice the squared rarity per
unit of expected work regardless of how long a branch is. This avoids
truncating the branches at a separate rarity-dependent time.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

private theorem discounted_mass {e t : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ht : t ∈ Icc (0:ℝ) 1) (T : Tape) :
    discount e T * weight e T ≤ prior t (fun a b => likelihood e a b T) := by
  have hp := mul_le_mul_of_nonneg_left (add_le_add
    (fair_dominance he true true T) (fair_dominance he false false T))
    (show 0 ≤ 1+t by linarith [ht.1])
  have hn := mul_le_mul_of_nonneg_left (add_le_add
    (fair_dominance he false true T) (fair_dominance he true false T)) (sub_nonneg.mpr ht.2)
  simp only [sgnBool,ite_true,Bool.false_eq_true,ite_false] at hp hn
  unfold prior weight
  linarith only [hp,hn]

private theorem discount_step {V M w w₁ w₂ p p₁ p₂ C d u x : ℝ}
    (hV : V + M ≤ 1) (hM : 0 ≤ M) (hw : 0 ≤ w) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hu : d*w ≤ u) (he : (w₁+w₂)/2 = w)
    (hp : p ≤ (p₁+p₂)/2 + C*w) (hp₁ : p₁ ≤ w₁) (hp₂ : p₂ ≤ w₂) :
    d*(V*w + M*p) ≤
      ((1-x)*d*(V*w₁ + M*p₁) + (1-x)*d*(V*w₂ + M*p₂))/2 +
        (M*C+x)*u := by
  have h₀ : (V*w₁+M*p₁ + (V*w₂+M*p₂))/2 ≤ w := by
    linarith only [mul_le_mul_of_nonneg_left hp₁ hM,mul_le_mul_of_nonneg_left hp₂ hM,
      mul_le_mul_of_nonneg_right hV hw,congrArg (fun y => V*y) he,congrArg (fun y => M*y) he]
  have h₁ : V*w+M*p ≤ (V*w₁+M*p₁+(V*w₂+M*p₂))/2 + M*C*w := by
    linarith only [mul_le_mul_of_nonneg_left hp hM,congrArg (fun y => V*y) he]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ M*C+x by positivity),
    mul_le_mul_of_nonneg_left h₁ hd, mul_le_mul_of_nonneg_left h₀ (mul_nonneg hd hx)]

theorem lowerRisk_flip {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {J : ℕ} (hJ : 0 < J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (T : Tape) (i : ℕ) :
    lowerRisk e J t T ≤ (lowerRisk e J t (read T i true) + lowerRisk e J t (read T i false))/2 +
      stepRate e J t * prior t (fun a b => likelihood e a b T) := by
  have hV : (1-e)^2*(1-t^2)+((1-e)*t+e)^2 ≤ 1 := by
    linarith only [mul_nonneg (mul_nonneg he.1.le
      (show 0 ≤ 1-e by linarith [he.2])) (sub_nonneg.mpr ht.2)]
  have hw : 0 ≤ weight e T := by
    unfold weight
    exact div_nonneg (add_nonneg
      ((survivor_pos he J true T).le.trans (survivor_le he J true T))
      ((survivor_pos he J false T).le.trans (survivor_le he J false T))) (by norm_num)
  have heq : (weight e (read T i true) + weight e (read T i false))/2 = weight e T := by
    unfold weight
    linarith only [baseline_split e true T i,baseline_split e false T i]
  have hpr : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
  have ho := odds_pos he
  unfold lowerRisk stepRate
  rw [discount_read,discount_read]
  exact discount_step hV (sq_nonneg _) hw (by positivity) (discount_nonneg he T)
    (by positivity) (discounted_mass he ht T) heq (potentialAt_flip he hJ T i)
    (potentialAt_le he hJ _) (potentialAt_le he hJ _)

/-- Finite-sample converse, for every reveal threshold and prior correlation. -/
theorem expected_bound {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {J : ℕ} (hJ : 0 < J)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {B : ℝ} (hB : 0 ≤ B) :
    expectedGain B e ≤ 1 - ((1-e)^2*(1-t^2) + ((1-e)*t+e)^2) + stepRate e J t * B :=
  expected_bound_of_step he hJ ht (lowerRisk_stop he hJ ht) (lowerRisk_flip he hJ ht) hB

theorem expected_upper {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), expectedGain B e / e ≤ budgetGain B + δ := by
  filter_upwards [expected_bound_limit hB hd,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with e h (he : 0 < e) hu
  obtain ⟨J,t,hJ,ht,h⟩ := h
  rw [div_le_iff₀ he,mul_comm _ e]
  exact (expected_bound ⟨he,hu⟩ hJ ht (show 0 ≤ B by linarith)).trans h

/-- The expected-work constant changes formula precisely at budget three. -/
theorem expected_fixed {B : ℝ} (hB : 1 ≤ B) :
    Tendsto (fun e => expectedGain B e / e) (𝓝[>] (0:ℝ)) (𝓝 (budgetGain B)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [expected_lower (show 0 < B by linarith)
      (show 0 < (budgetGain B-x)/2 by linarith)] with e h
    linarith only [h,hx]
  · intro x hx
    filter_upwards [expected_upper hB (show 0 < (x-budgetGain B)/2 by linarith)] with e h
    linarith only [h,hx]

end ThresholdHC.SharpConstants.Sparse
end
