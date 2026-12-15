import ThresholdHC.SharpConstants.SparsePotential
import ThresholdHC.SharpConstants.SparseTrial

/-!
# Rare deterministic coins. Optimizing the expected-work prior

Fix the correlation of the two signs at its limiting optimizer. Taking the
test depth large first gives an arbitrarily accurate finite price, after
which the error terms vanish with the rare mass.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

theorem expected_optimizer {B : ℝ} (hB : 1 ≤ B) :
    ∃ t ∈ Icc (0:ℝ) 1, 2*(1-t) + t^2/3*B = budgetGain B := by
  unfold budgetGain
  split
  · exact ⟨1,by norm_num,by ring⟩
  · have hb : 0 < B := by linarith
    refine ⟨3/B, ⟨by positivity, (div_le_one hb).mpr (by linarith)⟩, ?_⟩
    field_simp
    ring

private theorem price_limit : Tendsto price atTop (𝓝 3) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  change Tendsto (fun J => price J) atTop (𝓝 3)
  simpa only [Pi.inv_apply,price,div_eq_mul_inv,mul_zero,sub_zero] using
    (hp.inv_tendsto_atTop.const_mul 4).const_sub 3

private theorem step_limit (J : ℕ) (B t : ℝ) :
    Tendsto (fun e : ℝ =>
      2*(1-e)*(1-t) +
      (((1-e)*t+e)^2 * ((1-e)⁻¹ / price J + 10*e*((1-e)⁻¹*2^J)^2) + 2*e)*B)
        (𝓝[>] 0) (𝓝 (2*(1-t) + t^2/price J*B)) := by
  have he : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := he.const_sub 1
  have hh := h.inv₀ (by norm_num)
  have hc := (hh.div_const (price J)).add
    ((he.const_mul 10).mul ((hh.mul_const ((2:ℝ)^J)).pow 2))
  have hg := (((h.mul_const t).add he).pow 2).mul hc
  have hk := ((h.const_mul 2).mul_const (1-t)).add
    ((hg.add (he.const_mul 2)).mul_const B)
  simpa [div_eq_mul_inv] using hk

theorem expected_bound_limit {B : ℝ} (hB : 1 ≤ B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ (J : ℕ) (t : ℝ), 0 < J ∧ t ∈ Icc (0:ℝ) 1 ∧
      1 - ((1-e)^2*(1-t^2) + ((1-e)*t+e)^2) + stepRate e J t * B ≤ e * (budgetGain B + δ) := by
  obtain ⟨t,ht,heq⟩ := expected_optimizer hB
  have hu : Tendsto (fun J => 2*(1-t) + t^2/price J*B) atTop (𝓝 (budgetGain B)) := by
    rw [← heq]
    exact (((tendsto_const_nhds.div price_limit (by norm_num)).mul_const B).const_add _)
  have hv := hu.eventually (gt_mem_nhds (show budgetGain B < budgetGain B + δ by linarith))
  obtain ⟨J,hJ,hc⟩ := ((eventually_gt_atTop 0).and hv).exists
  filter_upwards [self_mem_nhdsWithin, (step_limit J B t).eventually (gt_mem_nhds hc)]
    with e (he : 0 < e) hh
  refine ⟨J,t,hJ,ht,le_trans ?_ (mul_le_mul_of_nonneg_left hh.le he.le)⟩
  unfold stepRate odds
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

end ThresholdHC.SharpConstants.Sparse
end

/-! # Charging the next flip to a particular label -/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

private theorem reserve_zero : reserve 0 = 0 := by norm_num [reserve]
private theorem reserve_ge {x : ℝ} (h : 2 ≤ x) : reserve x = 3*x/2-2 :=
  max_eq_left (by linarith)

private theorem reserve_next (J : ℕ) (w : List Bool) :
    reserve (2*ticket J true w) + reserve (2*ticket J false w) ≤
    2*(reserve (ticket J true w) + reserve (ticket J false w) + 1) := by
  rcases ticket_cases J w with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
  · norm_num [h,h',reserve]
  · norm_num [h,h',reserve]
  · rw [h',mul_zero,reserve_zero,reserve_ge h,reserve_ge (by linarith)]
    linarith
  · rw [h,mul_zero,reserve_zero,reserve_ge h',reserve_ge (by linarith)]
    linarith

private theorem reserve_bound {r : ℝ} (hr : 0 ≤ r) (J : ℕ) (b : Bool) (w : List Bool) :
    r * reserve (2*ticket J b w) ≤ 3*(r*2^J) := by
  have hu : reserve (2*ticket J b w) ≤ 3*2^J :=
    max_le (by linarith [ticket_bound J b w]) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu hr]

private def wordValue (c r i a b x y : ℝ) :=
  safeValue c (i+r*(reserve x + reserve y)) (a+r*x*a) (b+r*y*b)

private theorem before_reveal {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (i : ℝ) {J : ℕ} (hJ : 0 < J) (w : List Bool) :
    let x := ticket J true w
    let y := ticket J false w
    let W := wordValue (price J) r i a b
    W x y ≤ (W (2*x) 0 + W 0 (2*y))/2 +
      (r/price J + 10*(r*2^J)^2)*((a+r*x*a+(b+r*y*b))/2) := by
  intro x y W
  have hx : 0 ≤ x := ticket_nonneg J true w
  have hy : 0 ≤ y := ticket_nonneg J false w
  have h₀ : 0 ≤ r*(reserve x + reserve y) :=
    mul_nonneg hr (add_nonneg (le_max_right _ _) (le_max_right _ _))
  have h₁ : r*reserve (2*x)+r*reserve (2*y) ≤ 2*(r*(reserve x + reserve y)+r) := by
    dsimp [x,y]
    linarith only [mul_le_mul_of_nonneg_left (reserve_next J w) hr]
  have h₂ : r*x*a ≤ r*2^J*a := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ticket_bound J true w) hr) ha.le
  have h₃ : r*y*b ≤ r*2^J*b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ticket_bound J false w) hr) hb.le
  have h := safeValue_mid (i := i) ha hb (by positivity) (by positivity)
    h₂ h₃ (by positivity) hr h₀ (reserve_bound hr J true w) (reserve_bound hr J false w)
    h₁ (price_mem hJ).1
  have hx' : r*(2*x)*a = 2*(r*x*a) := by ring
  have hy' : r*(2*y)*b = 2*(r*y*b) := by ring
  simp only [W,wordValue,reserve_zero,add_zero,zero_add,mul_zero,zero_mul,hx',hy']
  exact h

private theorem after_reveal_cases {J : ℕ} (hJ : 0 < J) {w : List Bool}
    (hw : J ≤ w.length) :
    (ticket J true w = 0 ∧ ticket J false w = 0) ∨
    (ticket J true w = 2^J ∧ ticket J false w = 0) ∨
    (ticket J true w = 0 ∧ ticket J false w = 2^J) := by
  have hh (b : Bool) : ticket J b w = 0 ∨ ticket J b w = 2^J := by
    unfold ticket
    split
    next h => simpa only [le_antisymm h hw] using rareWord_cases b w
    · exact Or.inl rfl
  rcases hh true with h|h <;> rcases hh false with h'|h'
  · exact Or.inl ⟨h,h'⟩
  · exact Or.inr (Or.inr ⟨h,h'⟩)
  · exact Or.inr (Or.inl ⟨h,h'⟩)
  · have hh' := two_pow_lower hJ
    rcases ticket_cases J w with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> linarith

private theorem after_reveal {a b r i : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (hi : 0 ≤ i) {J : ℕ} (hJ : 0 < J) {w : List Bool} (hw : J ≤ w.length) :
    let x := ticket J true w
    let y := ticket J false w
    let W := wordValue (price J) r i a b
    W x y ≤ (W 0 0 + W 0 0)/2 +
      (r/price J + 10*(r*2^J)^2)*((a+r*x*a+(b+r*y*b))/2) := by
  dsimp only [wordValue]
  rw [add_self_div_two]
  rcases after_reveal_cases hJ hw with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩ <;>
    simp only [h,h',reserve_zero,add_zero,zero_add,mul_zero,zero_mul]
  · have hp : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
    exact le_add_of_nonneg_right (by positivity)
  · exact safeValue_reveal ha hb hi hr (two_pow_lower hJ)
  · rw [safeValue_comm, safeValue_comm _ i, add_comm a (b+_)]
    exact safeValue_reveal hb ha hi hr (two_pow_lower hJ)

theorem word_flip {a b r i : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hi : 0 ≤ i) {J : ℕ} (hJ : 0 < J) (w : List Bool) :
    let A := fun u => a+r*ticket J true u*a
    let B := fun u => b+r*ticket J false u*b
    let W := fun u => safeValue (price J)
      (i+r*(reserve (ticket J true u)+reserve (ticket J false u))) (A u) (B u)
    W w ≤ (W (true::w) + W (false::w))/2 +
      (r/price J + 10*(r*2^J)^2)*((A w+B w)/2) := by
  change wordValue (price J) r i a b (ticket J true w) (ticket J false w) ≤
    (wordValue (price J) r i a b (ticket J true (true::w)) (ticket J false (true::w)) +
     wordValue (price J) r i a b (ticket J true (false::w)) (ticket J false (false::w)))/2 + _
  by_cases hw : w.length < J
  · have hu (b c : Bool) : ticket J b (c::w) = if b = c then 2*ticket J b w else 0 := by
      simp only [ticket,List.length_cons,ite_eq_left (show w.length+1 ≤ J from hw),
        ite_eq_left hw.le,rareWord_cons]
    simp only [hu,ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false]
    exact before_reveal ha hb hr i hJ w
  · have hu (b c : Bool) : ticket J b (c::w) = 0 := ite_eq_right (by simp; omega)
    simp only [hu]
    exact after_reveal ha hb hr hi hJ (le_of_not_gt hw)

end ThresholdHC.SharpConstants.Sparse
end
