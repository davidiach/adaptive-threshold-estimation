import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import ThresholdHC.SharpConstants.Sparse
import ThresholdHC.SharpConstants.SparseTrial

/-!
# Unanimity trials for rare deterministic coins

A trial runs the first label until a change or n + 1 reads.
The score is the first sign on unanimity and zero on a change.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Real Finset
open scoped Topology

theorem large_unanimity {ι : Type*} {l : Filter ι} (n : ι → ℕ) (e : ι → ℝ)
    (he₀ : ∀ᶠ i in l, 0 < e i) (he : Tendsto e l (𝓝 0))
    (hn : Tendsto (fun i => e i * 2^n i) l atTop) :
    Tendsto (fun i => ((1/2:ℝ) + (e i)^2)^n i / e i) l (𝓝 0) := by
  have ht := hn.inv_tendsto_atTop.add (he.const_mul 4)
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [he₀] with i hi
    positivity
  filter_upwards [he₀,he.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
    with i hi hu
  have h (m : ℕ) : (1/2 + e i ^ 2)^m ≤ (1/2:ℝ)^m + 4*(e i)^2 := by
    induction m with
    | zero => simp [sq_nonneg]
    | succ m ih =>
      rw [pow_succ _ m,pow_succ (1/2:ℝ) m]
      have hp := pow_le_one₀ (by positivity : (0:ℝ) ≤ 1/2 + e i ^ 2)
        (show 1/2 + e i ^ 2 ≤ 1 by nlinarith) (n:=m)
      linarith only [ih,mul_le_mul_of_nonneg_right hp (sq_nonneg (e i)),sq_nonneg (e i)]
  refine (div_le_div_of_nonneg_right (h (n i)) hi.le).trans_eq ?_
  change _ = (e i * 2^n i)⁻¹ + 4*e i
  rw [add_div,one_div, inv_pow]
  field_simp

def trialMean (e a b : ℝ) (n : ℕ) :=
  e*b + (1-e)*a*((1/2+e^2)^(n+1)-(1/2-e^2)^(n+1))

def trialSecond (e : ℝ) (n : ℕ) :=
  e + (1-e)*((1/2+e^2)^(n+1)+(1/2-e^2)^(n+1))

def trialWork (e : ℝ) (n : ℕ) := 1 + ∑ j ∈ range n, trialSecond e j

theorem trialWork_pos {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/2)) (n : ℕ) :
    0 < trialWork e n := by
  have hp := he.1
  have hq : 0 ≤ 1/2-e^2 := by nlinarith [he.2]
  have hu : 0 ≤ 1-e := by linarith [he.2]
  unfold trialWork trialSecond
  positivity

theorem trialMean_bound {e a b : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/2))
    (ha : a ∈ Set.Icc (-1:ℝ) 1) (hb : b ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) :
    |trialMean e a b n - e*b| ≤ trialSecond e n - e ∧
      |trialMean e a b n| ≤ trialSecond e n := by
  have h₁ : 0 ≤ 1-e := by linarith [he.2]
  have h₂ : 0 ≤ 1/2-e^2 := by nlinarith [he.1,he.2]
  have hu : |trialMean e a b n - e*b| ≤ trialSecond e n - e := by
    rw [trialMean, add_sub_cancel_left, trialSecond, add_sub_cancel_left,
      abs_mul,abs_mul, abs_of_nonneg h₁]
    apply mul_le_mul (mul_le_of_le_one_right h₁ (abs_le.mpr ha)) _ (abs_nonneg _) h₁
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)])
  have ht : |e*b| ≤ e := by
    rw [abs_mul,abs_of_pos he.1]
    exact mul_le_of_le_one_right he.1.le (abs_le.mpr hb)
  exact ⟨hu, by linarith [abs_sub_abs_le_abs_sub (trialMean e a b n) (e*b)]⟩

/-- A longer trial cap than the logarithmic cutoff also suffices
for expected work. This choice avoids rounding logarithms. -/
def trialDepth (e : ℝ) := ⌈(√e)⁻¹⌉₊

private theorem trialDepth_limit : Tendsto trialDepth (𝓝[>] (0:ℝ)) atTop := by
  have hh : Tendsto (fun e : ℝ => √e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Real.sqrt_zero] using (continuous_sqrt.continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      exact Real.sqrt_pos.mpr he
  exact tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.comp hh)

theorem trial_unanimity_limit :
    Tendsto (fun e : ℝ => (1/2+e^2)^(trialDepth e+1)/e) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (show (0:ℝ) ≤ 3/4 by norm_num)
    (by norm_num)).comp trialDepth_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    positivity
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with e (he : 0 < e) hu
  have hl : (√e)⁻¹ ≤ (trialDepth e:ℝ) := Nat.le_ceil _
  have hs : e⁻¹ ≤ (trialDepth e:ℝ)^2 := by
    simpa only [inv_pow,Real.sq_sqrt he.le] using pow_le_pow_left₀ (by positivity) hl 2
  have hb : (1/2+e^2)^(trialDepth e+1) ≤ (3/4:ℝ)^trialDepth e := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (by positivity) (show 1/2+e^2 ≤ 1 by nlinarith)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) _)
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul hs hb (by positivity) (by positivity)

end ThresholdHC.SharpConstants.Sparse
end

/-! # Limiting work and second moment of one unanimity trial -/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Filter Real Finset
open scoped Topology

private theorem trialWork_closed {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/2)) (n : ℕ) :
    let p := 1/2+e^2
    let q := 1/2-e^2
    trialWork e n = 1 + e*n + (1-e)*((p-p^(n+1))/(1-p) + (q-q^(n+1))/(1-q)) := by
  intro p q
  have hp : 0 < 1-p := by unfold p; nlinarith [he.1,he.2]
  have hq : 0 < 1-q := by unfold q; nlinarith
  induction n with
  | zero => simp [trialWork]
  | succ n ih =>
    have hu : trialWork e (n+1) = trialWork e n + e + (1-e)*(p^(n+1)+q^(n+1)) := by
      unfold trialWork
      rw [sum_range_succ,trialSecond]
      unfold p q
      ring
    rw [hu,ih,pow_succ p (n+1),pow_succ q (n+1)]
    push_cast
    field_simp
    ring

theorem trialLimits :
    Tendsto (fun e => trialWork e (trialDepth e)) (𝓝[>] (0:ℝ)) (𝓝 3) ∧
    Tendsto (fun e => trialSecond e (trialDepth e)/e) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let l := 𝓝[>] (0:ℝ)
  let p := fun e : ℝ => 1/2 + e^2
  let q := fun e : ℝ => 1/2 - e^2
  have he : Tendsto (fun e : ℝ => e) l (𝓝 0) := nhdsWithin_le_nhds
  have hg : ∀ᶠ e in l, e ∈ Set.Ioo (0:ℝ) (1/2) :=
    (show ∀ᶠ e in l, 0 < e from self_mem_nhdsWithin).and (he.eventually (gt_mem_nhds (by norm_num)))
  have hp : Tendsto p l (𝓝 (1/2)) := by simpa only [p, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero] using (he.pow 2).const_add (1/2)
  have hq : Tendsto q l (𝓝 (1/2)) := by simpa only [q, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] using (he.pow 2).const_sub (1/2)
  have hu : Tendsto (fun e => p e ^ (trialDepth e + 1)/e) l (𝓝 0) := trial_unanimity_limit
  have hv : Tendsto (fun e => q e ^ (trialDepth e + 1)/e) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [hg] with e h
      exact div_nonneg (pow_nonneg (by unfold q; nlinarith [h.1,h.2]) _) h.1.le
    · filter_upwards [hg] with e h
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold q; nlinarith [h.1,h.2])
        (by unfold p q; nlinarith) _) h.1.le
  constructor
  · have hs : Tendsto (fun e : ℝ => e * (trialDepth e:ℝ)) l (𝓝 0) := by
      have hh := he.sqrt.add he
      simp only [sqrt_zero,zero_add] at hh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
      · filter_upwards [hg] with e h
        exact mul_nonneg h.1.le (Nat.cast_nonneg _)
      · filter_upwards [hg] with e h
        have h₀ := h.1
        have he' : e * (√e)⁻¹ = √e := by
          rw [← div_eq_mul_inv,div_eq_iff (by positivity),← sq,Real.sq_sqrt h₀.le]
        refine (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
          (show 0 ≤ (√e)⁻¹ by positivity)).le h₀.le).trans_eq ?_
        rw [mul_add,he',mul_one]
    have h₁ := (hp.sub (hu.mul he)).div (hp.const_sub 1) (by norm_num)
    have h₂ := (hq.sub (hv.mul he)).div (hq.const_sub 1) (by norm_num)
    have hh := (hs.const_add 1).add ((he.const_sub 1).mul (h₁.add h₂))
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [hg] with e h
    rw [trialWork_closed h]
    simp only [div_mul_cancel₀ _ h.1.ne', p, q]
  · have hh := ((he.const_sub 1).mul (hu.add hv)).const_add 1
    norm_num at hh
    refine hh.congr' ?_
    filter_upwards [hg] with e h
    rw [trialSecond,add_div,div_self h.1.ne',mul_div_assoc,add_div]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Realizing a series of unanimity trials by a sampling tree

The continuation is arbitrary. It has a common remaining work cost,
and its risk may depend on the score paid by this trial. The inductive
step below charges a flip only on a still-unanimous prefix.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Finset

private def runTape (T : Tape) (s : Bool) (n : ℕ) : Tape :=
  List.replicate (n+1) s :: T

private def runMass (e a b : ℝ) (T : Tape) (s : Bool) (n : ℕ) :=
  (1/2:ℝ)^(n+1) * likelihood e a b (runTape T s n)

private theorem repeated_word (s : Bool) (d : ℝ) (n : ℕ) :
    (1/2:ℝ)^n * word d (List.replicate n s) = (if s then 1/2+d else 1/2-d)^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [pow_succ,pow_succ _ n,← ih,List.replicate_succ]
    cases s <;> rw [word] <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> ring

private theorem runMass_sum (e a b : ℝ) (T : Tape) (n : ℕ) :
    runMass e a b T true n + runMass e a b T false n = likelihood e a b T * trialSecond e n ∧
    runMass e a b T true n - runMass e a b T false n = likelihood e a b T * trialMean e a b n := by
  have he (s : Bool) :
      runMass e a b T s n = likelihood e a b T *
        ((1-e)*((1+a)*(if s then 1/2+e^2 else 1/2-e^2)^(n+1) +
                (1-a)*(if s then 1/2-e^2 else 1/2+e^2)^(n+1))/2 +
          e*(if s then 1+b else 1-b)/2) := by
    have hu := repeated_word s (e^2) (n+1)
    have hv := repeated_word s (-(e^2)) (n+1)
    have hw := repeated_word s (1/2) (n+1)
    have hx := repeated_word s (-1/2) (n+1)
    rw [runMass,runTape]
    change (1/2:ℝ)^(n+1) * (factor e a b (List.replicate (n+1) s) * likelihood e a b T) = _
    rw [factor]
    cases s <;> norm_num [sub_eq_add_neg] at hu hv hw hx ⊢ <;>
      (first | rw [hw] | rw [hx]) <;>
      linarith only [congrArg (fun z => likelihood e a b T * (1-e)*(1+a)*z) hu,
        congrArg (fun z => likelihood e a b T * (1-e)*(1-a)*z) hv,
        congrArg (fun z => likelihood e a b T * e*(1+b)*z) hw,
        congrArg (fun z => likelihood e a b T * e*(1-b)*z) hx]
  rw [he true,he false]
  simp only [trialSecond,trialMean,ite_true,Bool.false_eq_true,ite_false]
  constructor <;> ring

private theorem run_step (T : Tape) (s : Bool) (m : ℕ) :
    read (runTape T s m) 0 s = runTape T s (m+1) := by
  simp [runTape,read,List.replicate_succ]

private theorem run_continue {e C : ℝ} (F G : ℝ → ℝ → ℝ)
    (hF : ∀ T, Trial e T (fun a b => likelihood e a b T * C)
        (fun a b => likelihood e a b T * F a b))
    (hG : ∀ T, Trial e T (fun a b => likelihood e a b T * C)
        (fun a b => likelihood e a b T * G a b))
    (T : Tape) (s : Bool) (n m : ℕ) :
    ∃ c f, Trial e (runTape T s m) c f ∧ ∀ a b,
      (1/2:ℝ)^(m+1)*c a b = runMass e a b T s m*C +
        ∑ j ∈ range n, runMass e a b T s (m+j) ∧
      (1/2:ℝ)^(m+1)*f a b = runMass e a b T s m*F a b +
        runMass e a b T s (m+n)*(G a b-F a b) := by
  induction n generalizing m with
  | zero =>
    refine ⟨_,_,hG _,fun a b => ?_⟩
    simp only [runMass,sum_range_zero,add_zero]
    constructor <;> ring
  | succ n ih =>
    obtain ⟨c,f,h,he⟩ := ih (m+1)
    rw [← run_step] at h
    let U := runTape T s m
    have hflip : Trial e U
        (fun a b => likelihood e a b U + (c a b + likelihood e a b (read U 0 (!s))*C)/2)
        (fun a b => (f a b + likelihood e a b (read U 0 (!s))*F a b)/2) := by
      unfold U
      cases s
      · simpa only [Bool.not_false,add_comm (c _ _), add_comm (f _ _)] using
          Trial.flip (T := runTape T false m) 0 (hF _) h
      · exact Trial.flip (T := runTape T true m) 0 h (hF _)
    refine ⟨_,_,hflip,fun a b => ?_⟩
    have hp : runMass e a b T s (m+1) +
        (1/2:ℝ)^(m+1+1)*likelihood e a b (read U 0 (!s)) = runMass e a b T s m := by
      rw [runMass,← run_step,runMass,pow_succ _ (m+1)]
      change _ + _ = (1/2:ℝ)^(m+1)*likelihood e a b U
      have hh : (likelihood e a b (read U 0 s) +
          likelihood e a b (read U 0 (!s)))/2 = likelihood e a b U := by
        cases s <;> simpa [add_comm] using likelihood_split e a b U 0
      unfold U at *
      linarith only [congrArg (fun z => (1/2:ℝ)^(m+1)*z) hh]
    obtain ⟨h₁,h₂⟩ := he a b
    rw [Finset.sum_range_succ',Nat.add_zero,show m+(n+1)=m+1+n by omega]
    have heq : (∑ j ∈ range n, runMass e a b T s (m+(j+1))) =
        ∑ j ∈ range n, runMass e a b T s (m+1+j) :=
      sum_congr rfl fun j _ => congrArg (runMass e a b T s) (by omega)
    rw [heq]
    simp only [Nat.add_zero]
    rw [pow_succ _ (m+1)] at h₁ h₂ hp
    have hz : (1/2:ℝ)^(m+1)*likelihood e a b U = runMass e a b T s m := rfl
    constructor
    · linarith only [h₁,hz,congrArg (fun z => z*C) hp]
    · linarith only [h₂,congrArg (fun z => z*F a b) hp]

private theorem run_initial (e a b : ℝ) (T : Tape) :
    runMass e a b T true 0 + runMass e a b T false 0 = likelihood e a b T := by
  rw [(runMass_sum e a b T 0).1,trialSecond]
  norm_num

private theorem read_fresh (T : Tape) (s : Bool) : read T T.length s = runTape T s 0 := by
  simp [read,runTape]

private def blockLoss (z α k μ V y : ℝ) :=
  (z-y + k*α*μ)^2 + k*α^2*(V-μ^2)

private theorem loss_next (z α k μ V y l p q : ℝ) (hs : p+q=l*V) (hd : p-q=l*μ) :
    l*blockLoss z α k μ V y +
    p*(blockLoss (z+α) α k μ V y - blockLoss z α k μ V y) +
    q*(blockLoss (z-α) α k μ V y - blockLoss z α k μ V y) =
    l*blockLoss z α (k+1) μ V y := by
  unfold blockLoss
  linear_combination α^2 * hs + 2*α*(z-y+k*α*μ) * hd

/-- k independent trials, started at a deterministic score z.
The expected cost and risk are specified exactly at every tape. -/
theorem trial_block (e : ℝ) (n k : ℕ) (α z : ℝ) (T : Tape) :
    Trial e T (fun a b => likelihood e a b T * (k*trialWork e n))
      (fun a b => likelihood e a b T * ((z-target e a b + k*α*trialMean e a b n)^2 +
        k*α^2*(trialSecond e n-(trialMean e a b n)^2))) := by
  induction k generalizing z T with
  | zero => simpa using Trial.stop (e := e) T z
  | succ k ih =>
    let F (u a b : ℝ) := blockLoss u α k (trialMean e a b n) (trialSecond e n) (target e a b)
    obtain ⟨c,f,hf,he⟩ := run_continue (C := k*trialWork e n) (F z) (F (z+α))
      (ih z) (ih (z+α)) T true n 0
    obtain ⟨d,g,hg,hd⟩ := run_continue (C := k*trialWork e n) (F z) (F (z-α))
      (ih z) (ih (z-α)) T false n 0
    rw [← read_fresh] at hf hg
    have hu := Trial.flip (T := T) T.length hf hg
    convert hu using 1
    · funext a b
      have h₁ := (he a b).1
      have h₂ := (hd a b).1
      simp only [Nat.zero_add,pow_one] at h₁ h₂
      have h₃ : (∑ j ∈ range n, runMass e a b T true j) +
          (∑ j ∈ range n, runMass e a b T false j) =
          likelihood e a b T * (trialWork e n-1) := by
        rw [← sum_add_distrib,trialWork,add_sub_cancel_left,mul_sum]
        exact sum_congr rfl fun j _ => (runMass_sum e a b T j).1
      push_cast
      linarith only [h₁,h₂,h₃,
        congrArg (fun v => v*(k*trialWork e n)) (run_initial e a b T)]
    · funext a b
      have h₁ := (he a b).2
      have h₂ := (hd a b).2
      simp only [Nat.zero_add,pow_one] at h₁ h₂
      have h₃ := congrArg (fun v => v*F z a b) (run_initial e a b T)
      have h₄ := loss_next z α k (trialMean e a b n) (trialSecond e n) (target e a b)
        _ _ _ (runMass_sum e a b T n).1 (runMass_sum e a b T n).2
      push_cast
      change likelihood e a b T * blockLoss z α (k+1:ℝ) (trialMean e a b n)
        (trialSecond e n) (target e a b) = _
      unfold F at h₁ h₂ h₃
      linarith only [h₁,h₂,h₃,h₄]

end ThresholdHC.SharpConstants.Sparse
end
