import ThresholdHC.SharpConstants.SparseCompare
import ThresholdHC.SharpConstants.SparsePriorityPolicy

/-!
# Exact fair-reference optimum in the critical window

The upper and lower bounds apply to the same policy space as the minimax
risk. Only the terminal payoff is changed to the long-run diagonal.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Finset

private theorem income_reduce (e : ℝ) (k j : ℕ) {p : ℕ → ℝ}
    (hp : Deadlines k (j+k+2) 0 p) :
    income e k (j+k+2) p =
      ∑ i ∈ range (j+1), (p (i+k+2)-p (i+k+1)) *
        ((1/2:ℝ)^(j-i) * runPrize e (2^(j-i)*2^(k+1))) := by
  have hz (t : ℕ) (ht : t ≤ k+1) : p t = 0 := by
    have hh := hp.hit t (by omega)
    have hu := (priority_upper k t).1 _ hh
    rw [(too_short k t).1 ht] at hu
    have hn {n : ℕ} {L : Multiset ℕ} {x : ℝ} (h : Hit k n L x) : 0 ≤ x := by
      induction h <;> positivity
    exact le_antisymm hu (hn hh)
  unfold income
  rw [hz 0 (by omega),zero_mul,zero_add,show j+k+2 = (k+1)+(j+1) by omega,
    Finset.sum_range_add,Finset.sum_eq_zero (s := range (k+1)),zero_add]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show (k+1)+(j+1)-((k+1+i)+1)=j-i by omega,show k+1+i=i+k+1 by omega]
    rfl
  · intro i hi
    have := Finset.mem_range.mp hi
    rw [hz (i+1) (by omega),hz i (by omega),sub_self,zero_mul]

private theorem income_exact {e : ℝ} (he' : e < 1)
    (k j : ℕ) (hj : j ≤ k+1) :
    income e k (j+k+2) (fun t => priority k t none) =
      e * ∑ i ∈ range (j+1), term (e*2^(j+k+2)/(1-e)) i := by
  rw [income_reduce e k j (priority_deadlines _ _).1, mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rw [first_hit k i (by omega),runPrize,term,div_pow,div_pow,one_pow,one_pow]
  let A := (2:ℝ)^(k+1)
  let B := (2:ℝ)^(j-i)
  let C := (2:ℝ)^(i+1)
  have he : (2:ℝ)^(j+k+2) = C*B*A := by
    unfold A B C
    rw [← pow_add, ← pow_add,show i+1+(j-i)+(k+1)=j+k+2 by omega]
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by unfold C; positivity
  have ha : 0 < A := by unfold A; positivity
  have h := sub_pos.mpr he'
  rw [he]
  change renewal i * (1/A) * (1/B * ((e*(B*A))^2 / (1-e+e*(B*A)))) =
    e*(renewal i*(e*(C*B*A)/(1-e))/(C+e*(C*B*A)/(1-e)))
  rw [show C+e*(C*B*A)/(1-e) = C * (1-e+e*(B*A))/(1-e) by field_simp]
  field_simp

/-- Exact optimum over all adaptive ordered binary trees at the hard cap. -/
theorem optimal_critical_payoff {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (k j : ℕ) (hj : j ≤ k+1) :
    let m := j+k+2
    IsGreatest (Set.range fun a : Policy m m => fair m (criticalPayoff e k) m a [])
      (e * ∑ i ∈ range (j+1), term (e*2^m/(1-e)) i) := by
  dsimp only
  have hu (a : Policy (j+k+2) (j+k+2)) :
      fair (j+k+2) (criticalPayoff e k) (j+k+2) a [] ≤
        e * ∑ i ∈ range (j+1), term (e*2^(j+k+2)/(1-e)) i := by
    obtain ⟨p,hp,hx⟩ := budget_empty he he' k _ a (by omega)
    exact hx.trans ((critical_long_run he he' k j hj).2 ⟨p,hp,income_reduce e k j hp⟩)
  obtain ⟨a,ha⟩ := priority_lower he he' k (j+k+2)
  rw [income_exact he' k j hj] at ha
  refine ⟨⟨a,le_antisymm (hu a) ha⟩,?_⟩
  rintro _ ⟨b,rfl⟩
  exact hu b

/-- The same explicit keep-until-change tree attains the optimum for
every cutoff in this range and every mixture parameter. -/
theorem keep_optimal_critical {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (k j : ℕ) (hj : j ≤ k+1) :
    let m := j+k+2
    fair m (criticalPayoff e k) m (keepPolicy m m none) [] =
      e * ∑ i ∈ range (j+1), term (e*2^m/(1-e)) i := by
  dsimp only
  refine le_antisymm ((optimal_critical_payoff he he' k j hj).2 ⟨keepPolicy _ _ none,rfl⟩) ?_
  rw [← income_exact he' k j hj]
  exact keep_lower he he' k _

end ThresholdHC.SharpConstants.Sparse
end

/-! # Exact minimax gain throughout the sparse transition window -/
noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Set
open scoped Topology

/-- Uniform expansion. The rescaled rarity can oscillate or even approach
zero. Only an upper bound is needed for this additive approximation. -/
theorem critical_window {ι : Type*} {l : Filter ι} {m : ι → ℕ} {e : ι → ℝ} {M : ℝ}
    (hm : Tendsto m l atTop) (he : Tendsto e l (𝓝[>] 0)) (hM : ∀ᶠ i in l, e i * 2^m i ≤ M) :
    Tendsto (fun i => hardGain (m i) (e i) / e i - criticalG (J (e i * 2^m i))) l (𝓝 0) :=
  critical_window_of_optimal (fun h h' k j hj => optimal_critical_payoff h h' k j hj) hm he hM

theorem critical_coefficient {ι : Type*} {l : Filter ι} {m : ι → ℕ} {e : ι → ℝ} {z : ℝ}
    (hm : Tendsto m l atTop) (he : Tendsto e l (𝓝[>] 0))
    (hz : Tendsto (fun i => e i * 2^m i) l (𝓝 z)) (hp : 0 < z) :
    Tendsto (fun i => hardGain (m i) (e i) / e i) l (𝓝 (criticalG (J z))) := by
  have hb : ∀ᶠ i in l, e i * 2^m i ≤ z+1 :=
    (hz.eventually (gt_mem_nhds (show z < z+1 by linarith))).mono fun _ h => h.le
  have ht : Tendsto (fun i => criticalG (J (e i * 2^m i))) l (𝓝 (criticalG (J z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := (hz.sub (tendsto_const_nhds (x := z))).abs
    rw [sub_self,abs_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [hz.eventually (lt_mem_nhds hp)] with i hi
    rw [Real.norm_eq_abs]
    exact (criticalG_lipschitz (J_positive hi).le (J_positive hp).le).trans (J_lipschitz hi.le hp.le)
  simpa only [sub_add_cancel,zero_add] using (critical_window hm he hb).add ht

/-- A concrete normalized coefficient at the dyadic transition. -/
theorem critical_dyadic :
    Tendsto (fun m : ℕ => hardGain m ((1/2:ℝ)^m) / ((1/2:ℝ)^m)) atTop (𝓝 (J 1)) ∧
      0.425012030511 < J 1 ∧ J 1 < 0.425012030512 := by
  have he : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num),Eventually.of_forall (fun _ => by exact Set.mem_Ioi.mpr (by positivity))⟩
  have hz : Tendsto (fun m : ℕ => (1/2:ℝ)^m * 2^m) atTop (𝓝 1) := by
    simp only [← mul_pow,show (1/2:ℝ)*2 = 1 by norm_num,one_pow]
    exact tendsto_const_nhds
  have h := critical_coefficient (m := fun i : ℕ => i) tendsto_id he hz zero_lt_one
  rw [criticalG,ite_eq_left (show J 1 ≤ 1 by linarith [critical_number.2])] at h
  exact ⟨h,critical_number⟩

end ThresholdHC.SharpConstants.Sparse
end
