import Mathlib.Analysis.Normed.Group.InfiniteSum
import ThresholdHC.SharpConstants.Sparse

/-!
# Uniform approximation of the critical renewal series

Explicit bounds cover nonconvergent critical parameters in a compact
interval as well as a sequence tending to any fixed positive z.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Finset Filter
open scoped Topology

private theorem term_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (i : ℕ) :
    |term x i - term y i| ≤ |x-y| * (1/2:ℝ)^(i+1) := by
  let A := (2:ℝ)^(i+1)
  have hp : 0 < A := by unfold A; positivity
  have he : term x i - term y i =
      renewal i*A*(x-y)/((A+x)*(A+y)) := by
    change renewal i*x/(A+x) - renewal i*y/(A+y) = _
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_mul,abs_of_nonneg (renewal_range i).1,abs_of_pos hp,
    abs_of_pos (by positivity : 0 < (A+x)*(A+y)),div_pow,one_pow]
  calc
    _ ≤ 1*A*|x-y|/(A*A) := by gcongr; exact (renewal_range i).2; all_goals linarith
    _ = _ := by change _ = _ * (1/A); field_simp

theorem J_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |J x - J y| ≤ |x-y| := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs := hg.mul_left (|x-y| *(1/2))
  rw [show |x-y| *(1/2)*(1-1/2:ℝ)⁻¹ = |x-y| by ring] at hs
  rw [J,J, ← (term_summable hx).tsum_sub (term_summable hy), ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun i => ?_
  simpa only [Real.norm_eq_abs,Pi.sub_apply,pow_succ',mul_assoc] using term_lipschitz hx hy i

theorem J_positive {x : ℝ} (hx : 0 < x) : 0 < J x := by
  refine lt_of_lt_of_le ?_ (J_bounds hx.le 1).1
  simp only [sum_range_one,term,renewal,pow_zero]
  positivity

theorem critical_uniform_error {e z : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (hz : 0 ≤ z) (n : ℕ) :
    |(∑ i ∈ range n, term (z/(1-e)) i) - J z| ≤
      z/(1-e) * ((1/2:ℝ)^n + e) := by
  have hp := sub_pos.mpr he'
  have hu : 0 ≤ z/(1-e) := by positivity
  obtain ⟨hl,hh⟩ := J_bounds hu n
  refine (abs_sub_le _ (J (z/(1-e))) _).trans ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hl),mul_add]
  refine add_le_add (by linarith only [hh]) ((J_lipschitz hu hz).trans_eq ?_)
  rw [show z/(1-e)-z = z/(1-e)*e by field_simp; ring,abs_of_nonneg (by positivity)]

theorem critical_series_limit {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {e z : ι → ℝ} {a : ℝ}
    (hn : Tendsto n l atTop) (he : Tendsto e l (𝓝 0)) (he₀ : ∀ᶠ i in l, 0 ≤ e i)
    (hz : Tendsto z l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun i => ∑ j ∈ range (n i), term (z i/(1-e i)) j) l (𝓝 (J a)) := by
  have ht := hz.div (he.const_sub 1) (by norm_num)
  have hh := ht.mul (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hn).add he)
  rw [zero_add,mul_zero] at hh
  have hd := hh.add ((hz.sub (tendsto_const_nhds (x := a))).abs)
  rw [sub_self,abs_zero,add_zero] at hd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [he₀,he.eventually (gt_mem_nhds zero_lt_one),
    hz.eventually (lt_mem_nhds ha)] with i hi hi' hzi
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (J (z i)) _).trans
    (add_le_add (critical_uniform_error hi hi' hzi.le _) (J_lipschitz hzi.le ha.le))

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Simultaneous deadlines and decreasing rewards for the sparse problem

A single policy induces its whole hitting-time distribution. The
interchange argument for each fixed deadline then yields optimality
for every nonnegative decreasing reward, by finite summation by parts.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Multiset Finset

/-- The probability of a hit by time t, for every t up to the cap r.
The target length is k+2. A hit is an absorbing success. -/
inductive Deadlines (k : ℕ) : ℕ → Multiset ℕ → (ℕ → ℝ) → Prop
  | terminal (L : Multiset ℕ) (p : ℕ → ℝ) (hp : p 0 = 0) : Deadlines k 0 L p
  | fresh {r L p q f} (hp : Deadlines k r (k ::ₘ L) p) (hq : Deadlines k r (k ::ₘ L) q)
      (h0 : f 0 = 0) (h : ∀ j ≤ r, f (j+1) = (p j + q j)/2) :
      Deadlines k (r+1) L f
  | last {r L p f} (hp : Deadlines k r L p)
      (h0 : f 0 = 0) (h : ∀ j ≤ r, f (j+1) = (1 + p j)/2) :
      Deadlines k (r+1) (0 ::ₘ L) f
  | play {r L n p q f} (hp : Deadlines k r (n ::ₘ L) p) (hq : Deadlines k r L q)
      (h0 : f 0 = 0) (h : ∀ j ≤ r, f (j+1) = (p j + q j)/2) :
      Deadlines k (r+1) ((n+1) ::ₘ L) f

theorem Deadlines.hit {k r : ℕ} {L : Multiset ℕ} {p : ℕ → ℝ}
    (h : Deadlines k r L p) (t : ℕ) (ht : t ≤ r) : Hit k t L (p t) := by
  induction h generalizing t with
  | terminal L p hp =>
    rw [show t = 0 by omega,hp]
    exact .terminal _
  | fresh _ _ h₀ he ih ij =>
    cases t with
    | zero => rw [h₀]; exact .terminal _
    | succ t =>
      rw [he t (by omega)]
      exact .fresh (ih t (by omega)) (ij t (by omega))
  | last _ h₀ he ih =>
    cases t with
    | zero => rw [h₀]; exact .terminal _
    | succ t =>
      rw [he t (by omega)]
      exact .last (ih t (by omega))
  | play _ _ h₀ he ih ij =>
    cases t with
    | zero => rw [h₀]; exact .terminal _
    | succ t =>
      rw [he t (by omega)]
      exact .play (ih t (by omega)) (ij t (by omega))

theorem priority_deadlines (k r : ℕ) :
    Deadlines k r 0 (fun t => priority k t none) ∧
    ∀ n, Deadlines k r {n} (fun t => priority k t (some n)) := by
  induction r with
  | zero => exact ⟨.terminal _ _ rfl,fun _ => .terminal _ _ rfl⟩
  | succ r ih =>
    constructor
    · exact .fresh (ih.2 k) (ih.2 k) rfl (fun j _ => by rw [priority]; ring)
    · rintro (_|n)
      · exact .last ih.1 rfl (fun _ _ => rfl)
      · exact .play (ih.2 n) ih.1 rfl (fun _ _ => rfl)

private theorem compare_rewards (p q h : ℕ → ℝ) (j : ℕ)
    (h₀ : p 0 = q 0) (hp : ∀ i ≤ j+1, p i ≤ q i)
    (hm : Antitone h) (hh : ∀ i, 0 ≤ h i) :
    (∑ i ∈ range (j+1), (p (i+1)-p i)*h i) ≤
      ∑ i ∈ range (j+1), (q (i+1)-q i)*h i := by
  have aux (n : ℕ) (hn : n ≤ j) :
      (∑ i ∈ range (n+1), (p (i+1)-p i)*h i) + (q (n+1)-p (n+1))*h n ≤
        ∑ i ∈ range (n+1), (q (i+1)-q i)*h i := by
    induction n with
    | zero => simp only [zero_add,Finset.sum_range_one,h₀]; exact le_of_eq (by ring)
    | succ n ih =>
      rw [sum_range_succ _ (n+1), sum_range_succ _ (n+1)]
      have hs := mul_le_mul_of_nonneg_left (hm (Nat.le_succ n))
        (sub_nonneg.mpr (hp (n+1) (by omega)))
      linarith only [hs,ih (by omega)]
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (hp _ le_rfl)) (hh _))).trans (aux j le_rfl)

private theorem hit_nonneg {k r : ℕ} {L : Multiset ℕ} {x : ℝ} (h : Hit k r L x) :
    0 ≤ x := by
  induction h <;> positivity

/-- A reward depending on the first hit at flip i+k+2. No earlier hit
is possible. The same priority policy works at every deadline. -/
theorem optimal_decreasing_reward (k j : ℕ) (hj : j ≤ k+1)
    (h : ℕ → ℝ) (hm : Antitone h) (hh : ∀ i, 0 ≤ h i) :
    IsGreatest {v : ℝ | ∃ p, Deadlines k (j+k+2) 0 p ∧
        v = ∑ i ∈ range (j+1), (p (i+k+2)-p (i+k+1))*h i}
      (∑ i ∈ range (j+1), renewal i * (1/2:ℝ)^(k+1) * h i) := by
  let P := fun t => priority k t none
  have he : (∑ i ∈ range (j+1), (P (i+k+2)-P (i+k+1))*h i) =
      ∑ i ∈ range (j+1), renewal i * (1/2:ℝ)^(k+1) * h i := by
    refine sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show P (i+k+2)-P (i+k+1) = _ from first_hit k i (by omega)]
  rw [← he]
  refine ⟨⟨P,(priority_deadlines _ _).1,rfl⟩,?_⟩
  rintro v ⟨p,hp,rfl⟩
  have hu (i : ℕ) (hi : i ≤ j+1) : p (i+k+1) ≤ P (i+k+1) :=
    (priority_upper k _).1 _ (hp.hit _ (by omega))
  have hz : p (0+k+1) = P (0+k+1) := by
    refine le_antisymm (hu 0 (by omega)) ?_
    rw [show P (0+k+1) = 0 from (too_short k _).1 (by omega)]
    exact hit_nonneg (hp.hit _ (by omega))
  have hcmp := compare_rewards (fun i => p (i+k+1)) (fun i => P (i+k+1)) h j hz hu hm hh
  simpa only [show ∀ i : ℕ, i+1+k+1 = i+k+2 by intro i; omega] using hcmp

end ThresholdHC.SharpConstants.Sparse
end

/-!
# The one-long-run contribution in the critical window

Once a long run has been reached, the contribution of that specific
label is maximized by reading it on every remaining flip. The resulting
reward decreases with the hit time. This gives an exact finite optimum
for the long-run part of the fair-reference calculation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Finset

/-- Diagonal contribution of one unanimous label of fair likelihood W. -/
def runPrize (e W : ℝ) := (e*W)^2/(1-e+e*W)

/-- Available actions after a first hit. A read of the marked label
doubles its likelihood on a match and kills it on a mismatch. Reading
another label may alter the future policy, leaving this likelihood fixed. -/
inductive Continuation (e : ℝ) : ℕ → ℝ → ℝ → Prop
  | done (W : ℝ) : Continuation e 0 W (runPrize e W)
  | other {r W x y} : Continuation e r W x → Continuation e r W y →
      Continuation e (r+1) W ((x+y)/2)
  | same {r W x} : Continuation e r (2*W) x → Continuation e (r+1) W (x/2)

private theorem prize_double {e W : ℝ} (he : 0 ≤ e) (he' : e < 1) (hw : 0 ≤ W) :
    runPrize e W ≤ runPrize e (2*W)/2 := by
  have hp := sub_pos.mpr he'
  unfold runPrize
  field_simp
  linarith only [mul_nonneg hp.le (sq_nonneg (e*W))]

theorem continuation_optimal {e W : ℝ} (he : 0 ≤ e) (he' : e < 1) (hw : 0 ≤ W) (r : ℕ) :
    IsGreatest {x : ℝ | Continuation e r W x}
      ((1/2:ℝ)^r * runPrize e (2^r*W)) := by
  induction r generalizing W with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨.done W,?_⟩
    intro x h
    cases h
    exact le_rfl
  | succ r ih =>
    have hh := ih (W := 2*W) (by positivity)
    have hstep : (1/2:ℝ)^(r+1) * runPrize e (2^(r+1)*W) =
        ((1/2:ℝ)^r * runPrize e (2^r*(2*W)))/2 := by
      rw [pow_succ,pow_succ,mul_assoc (2^r) 2]
      ring
    rw [hstep]
    refine ⟨.same hh.1,?_⟩
    intro x h
    cases h with
    | same ha => exact div_le_div_of_nonneg_right (hh.2 ha) (by norm_num)
    | other ha hb =>
      have hd := prize_double he he' (W := 2^r*W) (by positivity)
      rw [show 2*(2^r*W) = (2:ℝ)^r*(2*W) by ring] at hd
      linarith only [(ih hw).2 ha,(ih hw).2 hb,mul_le_mul_of_nonneg_left hd
        (by positivity : 0 ≤ (1/2:ℝ)^r)]

private theorem prize_at_hit {e : ℝ} (k j i : ℕ) (hi : i ≤ j) :
    (1/2:ℝ)^(j-i) * runPrize e (2^(j-i)*2^(k+1)) =
      (2:ℝ)^(k+1)*e*(e*2^(j+k+2))/(2^(i+1)*(1-e)+e*2^(j+k+2)) := by
  let A := (2:ℝ)^(k+1)
  let B := (2:ℝ)^(j-i)
  let C := (2:ℝ)^(i+1)
  have he : (2:ℝ)^(j+k+2) = C*B*A := by
    unfold A B C
    rw [← pow_add, ← pow_add,show i+1+(j-i)+(k+1)=j+k+2 by omega]
  have hb : 0 < B := by unfold B; positivity
  have hc : 0 < C := by unfold C; positivity
  rw [div_pow,one_pow,he]
  change 1/B * runPrize e (B*A) = A*e*(e*(C*B*A))/(C*(1-e)+e*(C*B*A))
  rw [show C*(1-e)+e*(C*B*A) = C*(1-e+e*(B*A)) by ring,runPrize]
  field_simp

/-- Exact optimum over the first-hit distributions of adaptive policies
with cap m = j+k+2 and target k+2. The condition j ≤ k+1 prevents two
different labels from both reaching the target. -/
theorem critical_long_run {e : ℝ} (he : 0 ≤ e) (he' : e < 1)
    (k j : ℕ) (hj : j ≤ k+1) :
    IsGreatest {v : ℝ | ∃ p, Deadlines k (j+k+2) 0 p ∧
        v = ∑ i ∈ range (j+1), (p (i+k+2)-p (i+k+1)) *
          ((1/2:ℝ)^(j-i) * runPrize e (2^(j-i)*2^(k+1)))}
      (e * ∑ i ∈ range (j+1), term (e*2^(j+k+2)/(1-e)) i) := by
  let z := e*2^(j+k+2)
  let h := fun i : ℕ => (2:ℝ)^(k+1)*e*z/(2^(i+1)*(1-e)+z)
  have hp := sub_pos.mpr he'
  have hz : 0 ≤ z := by unfold z; positivity
  have hm : Antitone h := by
    intro i l hil
    unfold h
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    gcongr; norm_num
  have hn : ∀ i, 0 ≤ h i := by intro i; unfold h; positivity
  have ho := optimal_decreasing_reward k j hj h hm hn
  have hsum : (∑ i ∈ range (j+1), renewal i * (1/2:ℝ)^(k+1) * h i) =
      e * ∑ i ∈ range (j+1), term (z/(1-e)) i := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold h term
    rw [div_pow,one_pow]
    field_simp
  have eq (p : ℕ → ℝ) :
      (∑ i ∈ range (j+1), (p (i+k+2)-p (i+k+1)) *
        ((1/2:ℝ)^(j-i) * runPrize e (2^(j-i)*2^(k+1)))) =
        ∑ i ∈ range (j+1), (p (i+k+2)-p (i+k+1)) * h i := by
    refine sum_congr rfl fun i hi => ?_
    rw [prize_at_hit k j i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [hsum] at ho
  simp_rw [eq]
  exact ho

end ThresholdHC.SharpConstants.Sparse
end
