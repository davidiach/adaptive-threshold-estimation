import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Bernoulli
import ThresholdHC.SharpConstants.BudgetTrees
import ThresholdHC.SharpConstants.CallMoments
import ThresholdHC.SharpConstants.FiniteBound

/-! # The survival and continuation probabilities on an observed tape -/

noncomputable section

namespace ThresholdHC.SharpConstants

def heatHeads (x : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if x j then 1 else 0

def heatPad {n : ℕ} (w : Fin n → Bool) (j : ℕ) : Bool :=
  if hj : j < n then w ⟨j,hj⟩ else false

def heatChance (x : ℕ → Bool) (j : ℕ) :=
  heatContinue j (heatAbs (heatHeads x (j+1)) (j+1-heatHeads x (j+1)))

def heatSurvive (x : ℕ → Bool) (m : ℕ) := ∏ j ∈ Finset.range m, heatChance x j

theorem heatHeads_le (x : ℕ → Bool) (n : ℕ) : heatHeads x n ≤ n := by
  unfold heatHeads
  refine le_trans (Finset.sum_le_sum (g := fun _ => 1) (fun _ _ => ?_)) (by simp)
  split <;> omega

theorem heatHeads_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ j < n, x j = y j) :
    heatHeads x n = heatHeads y n := by
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

end ThresholdHC.SharpConstants
end

/-! # The heat call as an experiment on individual Bernoulli words

The identity holds for any measurable sign kernel and any test function
on cost and score. Positive and negative drifts may have different laws. -/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Set Finset
open ThresholdHC.Tier6 (Gap)

private theorem heatWord_row_mixture (n : ℕ) (x t : ℝ)
    (F : ℝ → ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (hF : ∀ y u v, u+v=n → F y u v = heatLike y u v * F 0 u v) :
    t * heatRow n (fun u v => F x u v * G u v) +
      (1-t) * heatRow n (fun u v => F (-x) u v * G u v) =
    heatRow n (fun u v => (t * heatLike x u v + (1-t) * heatLike (-x) u v) *
      (F 0 u v * G u v)) := by
  rw [mul_comm t, mul_comm (1-t), ← heatRow_mul, ← heatRow_mul, ← heatRow_add]
  refine heatRow_congr fun u v hn => ?_
  rw [hF x _ _ hn, hF (-x) _ _ hn]
  ring

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
  {q : Gap → ℝ} (hq : Measurable q) (hb : ∀ d, q d ∈ Icc (0:ℝ) 1)

include hq hb

private theorem heatWord_mix_integrable (u v : ℕ) :
    Integrable (fun d => q d * heatLike (2*d.val) u v + (1-q d) * heatLike (-(2*d.val)) u v) μ := by
  refine Integrable.of_mem_Icc 0 (2^(u+v):ℝ) (by unfold heatLike; fun_prop) (ae_of_all _ ?_)
  intro d
  have hd : |2*d.val| ≤ 1 := by rw [abs_le]; constructor <;> linarith [d.property.1,d.property.2]
  have hl (x : ℝ) (hx : |x| ≤ 1) : heatLike x u v ∈ Icc (0:ℝ) (2^(u+v)) := by
    refine ⟨heatLike_nonneg hx _ _, ?_⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    rw [heatLike, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _)
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by exact pow_nonneg (by linarith) _) (by positivity)
  have hp := hl _ hd
  have hn := hl (-(2*d.val)) (by rwa [abs_neg])
  have ha := (hb d).1
  have hc := sub_nonneg.mpr (hb d).2
  exact ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hc hn.1),
    (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha)
      (mul_le_mul_of_nonneg_left hn.2 hc)).trans_eq (by ring)⟩

omit [IsProbabilityMeasure μ] hq hb in
private theorem heatWord_mix_integral (n u v : ℕ) (hn : u+v=n) :
    (∫ d, q d * heatLike (2*d.val) u v + (1-q d) * heatLike (-(2*d.val)) u v ∂μ) =
      2^n * wordLaw μ q n u := by
  rw [wordLaw, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have hp : 1+2*d.val = 2*(1/2+d.val) := by ring
  have hm : 1-2*d.val = 2*(1/2-d.val) := by ring
  simp only [heatLike, show n-u=v by omega, sub_neg_eq_add, ← sub_eq_add_neg, hp, hm, mul_pow]
  rw [← hn, pow_add]
  ring

private theorem heatWord_row_integral (n : ℕ) (F : ℝ → ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (hF : ∀ y u v, u+v=n → F y u v = heatLike y u v * F 0 u v) :
    let T (d : Gap) := q d * heatRow n (fun u v => F (2*d.val) u v * G u v) +
      (1-q d) * heatRow n (fun u v => F (-(2*d.val)) u v * G u v)
    Integrable T μ ∧ (∫ d, T d ∂μ) =
      heatWords n (F 0) (fun u v => wordLaw μ q n u * G u v) := by
  dsimp only
  simp_rw [heatWord_row_mixture n _ _ F G hF]
  unfold heatWords heatRow
  constructor
  · exact integrable_finsetSum _ fun u _ => (heatWord_mix_integrable μ hq hb u _).mul_const _
  rw [integral_finsetSum _ (fun u _ => (heatWord_mix_integrable μ hq hb u _).mul_const _)]
  refine sum_congr rfl fun u hu => ?_
  rw [integral_mul_const, heatWord_mix_integral μ n u (n-u)
    (by simp only [Finset.mem_range] at hu; omega)]
  ring

/-- Decomposition by depth and head count, with the forced-cap atom kept
separate. No measurability of g is required on the finite support. -/
theorem heatCallLaw_word (N : ℕ) (g : ℝ × ℝ → ℝ) :
    (∫ a, g a ∂heatCallLaw μ q N) =
      (∑ n ∈ range N, heatWords (n+1) (heatStop 0 n)
        (fun u v => wordLaw μ q (n+1) u * g ((n:ℝ)+1, heatPay (n+1) u v))) +
      heatWords N (heatLive 0 N) (fun u _ => wordLaw μ q N u * g ((N:ℝ),0)) := by
  let F (n : ℕ) (x : ℝ) :=
    heatRow (n+1) (fun u v => heatStop x n u v * g ((n:ℝ)+1,heatPay (n+1) u v))
  let G (x : ℝ) := heatRow N (fun u v => heatLive x N u v * g (N,0))
  have hs (n : ℕ) := heatWord_row_integral μ hq hb (n+1) (fun x => heatStop x n)
    (fun u v => g ((n:ℝ)+1,heatPay (n+1) u v)) (by
      intro y u v hn
      rw [heatStop, heatStop, heatIncoming_eq _ _ _ _ hn, heatIncoming_eq _ _ _ _ hn]
      simp [heatLike, mul_assoc])
  have hl := heatWord_row_integral μ hq hb N (fun x => heatLive x N)
    (fun _ _ => g (N,0)) (by
      intro y u v hn
      rw [heatLive_eq _ _ _ _ hn, heatLive_fair _ _ _ hn])
  rw [heatCallLaw_expectation μ q hq hb N g (fun x => (∑ n ∈ range N, F n x) + G x)
    (fun x => by simpa only [F,G,heatRow_mul] using heatCallWeight_sum N x g)]
  have he (d : Gap) :
      q d * ((∑ n ∈ range N, F n (2*d.val)) + G (2*d.val)) +
        (1-q d) * ((∑ n ∈ range N, F n (-(2*d.val))) + G (-(2*d.val))) =
      (∑ n ∈ range N, (q d * F n (2*d.val) + (1-q d) * F n (-(2*d.val)))) +
        (q d * G (2*d.val) + (1-q d) * G (-(2*d.val))) := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  simp_rw [he]
  rw [integral_add (integrable_finsetSum _ (fun n _ => (hs n).1)) hl.1,
    integral_finsetSum _ (fun n _ => (hs n).1), hl.2]
  exact congrArg (· + _) (Finset.sum_congr rfl fun n _ => (hs n).2)

end ThresholdHC.SharpConstants
end

/-!
# Finite path sums for the heat rule

Appending a final bit leaves all preceding continuation decisions unchanged.
This gives a direct induction from the weighted sum on binary words to the
incoming, live and stopped masses on the lattice of head and tail counts.
-/

noncomputable section

namespace ThresholdHC.SharpConstants

private theorem heatPad_snoc {n : ℕ} (w : Fin n → Bool) (a : Bool) :
    let y := heatPad (Fin.snoc w a : Fin (n+1) → Bool)
    heatSurvive y n = heatSurvive (heatPad w) n ∧
      heatHeads y (n+1) = heatHeads (heatPad w) n + (if a then 1 else 0) := by
  intro y
  have he (j : ℕ) (hj : j < n) : y j = heatPad w j := by
    unfold y heatPad
    rw [dite_eq_left (show j < n+1 by omega), dite_eq_left hj]
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Bool) a w ⟨j,hj⟩
  have hl : y n = a := by
    unfold y heatPad
    rw [dite_eq_left (Nat.lt_succ_self _)]
    exact Fin.snoc_last (α := fun _ : Fin (n+1) => Bool) a w
  constructor
  · apply Finset.prod_congr rfl
    intro j hj
    have hu := Finset.mem_range.mp hj
    unfold heatChance
    rw [heatHeads_congr (x := y) (y := heatPad w) (n := j+1) (fun i hi => he i (by omega))]
  · rw [heatHeads, Finset.sum_range_succ, hl]
    exact congrArg (· + (if a then 1 else 0)) (heatHeads_congr he)

private theorem heat_sum_arrive (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ w : Fin (n+1) → Bool, let x := heatPad w; let u := heatHeads x (n+1);
      heatSurvive x n * g u (n+1-u)) =
    ∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
      heatSurvive x n * (g u (n-u+1) + g (u+1) (n-u)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)), Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.snocEquiv_apply, (heatPad_snoc w true).1, (heatPad_snoc w true).2,
    (heatPad_snoc w false).1, (heatPad_snoc w false).2, ite_true, Bool.false_eq_true, ite_false,
    Nat.add_zero, Nat.add_sub_add_right]
  have hi := heatHeads_le (heatPad w) n
  rw [show n+1-heatHeads (heatPad w) n = n-heatHeads (heatPad w) n+1 by omega]
  ring

theorem heat_sum_live (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ w : Fin n → Bool, let x := heatPad w; let u := heatHeads x n;
      heatSurvive x n * g u (n-u)) = heatWords n (heatLive 0 n) g := by
  induction n generalizing g with
  | zero => simp [heatWords, heatRow, heatLive, heatSurvive, heatHeads]
  | succ n ih =>
    let G (u v : ℕ) := heatContinue n (heatAbs u v) * g u v
    have h : heatWords (n+1) (heatLive 0 (n+1)) g =
        heatWords (n+1) (heatIncoming 0 (heatLive 0 n)) G := by
      refine heatRow_congr fun u v _ => ?_
      unfold G
      rw [heatLive]
      ring
    rw [h, heatWords_step, ← ih, ← heat_sum_arrive]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [G,heatSurvive]
    rw [Finset.prod_range_succ, mul_assoc]
    rfl

theorem heat_sum_stop (n : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ w : Fin (n+1) → Bool, let x := heatPad w; let u := heatHeads x (n+1);
      (heatSurvive x n - heatSurvive x (n+1)) * g u (n+1-u)) =
      heatWords (n+1) (heatStop 0 n) g := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [heat_sum_arrive, heat_sum_live (n+1) g,
    heat_sum_live n (fun u v => g u (v+1) + g (u+1) v), ← heatWords_stop_live, add_sub_cancel_right]

end ThresholdHC.SharpConstants
end

/-!
# A finite private seed for a capped heat call

One independent continuation bit is allocated to each time and observed
head count. On any fixed tape the indices queried at distinct times are
distinct, so the probability of remaining active is the survival product.
-/

noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory ProbabilityTheory

abbrev HeatSeed (N : ℕ) := (Fin N × Fin (N+1)) → Bool

def heatSeedLaw (N : ℕ) : Measure (HeatSeed N) :=
  Measure.pi (fun i : Fin N × Fin (N+1) => bernoulliMeasure true false
    ⟨heatContinue i.1.val (heatAbs i.2.val (i.1.val+1-i.2.val)), heatContinue_mem _ _⟩)

def heatKeep {N : ℕ} (s : HeatSeed N) (x : ℕ → Bool) (j : ℕ) : Bool :=
  if hj : j < N then
    s (⟨j,hj⟩, ⟨heatHeads x (j+1), by have := heatHeads_le x (j+1); omega⟩)
  else false

def heatActive {N : ℕ} (x : ℕ → Bool) (n : ℕ) : Set (HeatSeed N) :=
  {s | ∀ j < n, heatKeep s x j = true}

theorem heatSeedLaw_probability (N : ℕ) : IsProbabilityMeasure (heatSeedLaw N) := by
  unfold heatSeedLaw
  infer_instance

theorem heatActive_mass {N n : ℕ} (x : ℕ → Bool) (hn : n ≤ N) :
    (heatSeedLaw N).real (heatActive x n) = heatSurvive x n := by
  let idx : Fin n → Fin N × Fin (N+1) := fun j =>
    (⟨j.val, by omega⟩,
      ⟨heatHeads x (j.val+1), by have := heatHeads_le x (j.val+1); omega⟩)
  have hi : Function.Injective idx := by
    intro i j h
    exact Fin.ext (congrArg (fun t => t.1.val) h)
  let visited := Finset.univ.image idx
  have ha : heatActive (N := N) x n =
      (visited : Set (Fin N × Fin (N+1))).pi (fun _ => ({true} : Set Bool)) := by
    ext s
    constructor
    · intro hs i hi'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi'
      have h := hs j.val j.isLt
      rw [heatKeep, dite_eq_left (show j.val < N by omega)] at h
      exact h
    · intro hs j hj
      rw [heatKeep, dite_eq_left (show j < N by omega)]
      exact hs (idx ⟨j,hj⟩) (Finset.mem_image.mpr ⟨⟨j,hj⟩, Finset.mem_univ _, rfl⟩)
  rw [ha, Measure.real, heatSeedLaw, Measure.pi_pi_finset, ENNReal.toReal_prod,
    heatSurvive, Finset.prod_range]
  unfold visited
  rw [Finset.prod_image hi.injOn]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl
    (by simp)

end ThresholdHC.SharpConstants
end

/-!
# The stopped heat call on a hidden coin's observable tape

The first failed continuation at transition j pays on row j+1.
If all N decisions continue, the call consumes N flips and pays zero.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset

local notation "Tape" => ℕ → Bool
variable {N : ℕ}

private theorem heat_fail_exists (s : HeatSeed N) (x : Tape) :
    ∃ j : ℕ, heatKeep s x j = false := ⟨N,by simp [heatKeep]⟩

/-- Zero-based transition number of the first natural stop, or N. -/
def heatFirst (s : HeatSeed N) (x : Tape) := Nat.find (heat_fail_exists s x)

theorem heatFirst_le (s : HeatSeed N) (x : Tape) : heatFirst s x ≤ N :=
  Nat.find_min' (heat_fail_exists s x) (by simp [heatKeep])

theorem heatActive_iff (s : HeatSeed N) (x : Tape) (m : ℕ) :
    s ∈ heatActive x m ↔ m ≤ heatFirst s x := by
  constructor
  · intro hm
    by_contra! h
    have e : heatKeep s x (heatFirst s x) = false := Nat.find_spec (heat_fail_exists s x)
    exact Bool.false_ne_true (e.symm.trans (hm _ h))
  · intro hm j hj
    exact Bool.eq_true_of_not_eq_false (Nat.find_min (heat_fail_exists s x) (hj.trans_le hm))

theorem heatKeep_congr (s : HeatSeed N) {x y : Tape} {j : ℕ}
    (h : ∀ i < j+1, x i = y i) : heatKeep s x j = heatKeep s y j := by
  unfold heatKeep
  split_ifs
  · congr 1
    exact Prod.ext rfl (Fin.ext (heatHeads_congr h))
  · rfl

theorem heatActive_congr {x y : Tape} {m : ℕ} (h : ∀ i < m, x i = y i) :
    heatActive (N := N) x m = heatActive y m := by
  ext s
  exact forall_congr' fun j => forall_congr' fun hj =>
    by rw [heatKeep_congr s (fun i (hi : i < j+1) => h i (by omega))]

/-- Number of observed flips and signed score, as functions of the
pre-sampled continuation bits and a single observable binary tape. -/
def heatTapeCost (N : ℕ) (a : HeatSeed N × (Tape)) : ℕ :=
  min N (heatFirst a.1 a.2 + 1)

def heatTapeScore (N : ℕ) (a : HeatSeed N × (Tape)) : ℝ :=
  let j := heatFirst a.1 a.2
  let k := heatHeads a.2 (j+1)
  if j < N then heatPay (j+1) k (j+1-k) else 0

theorem heatTapeCost_pos (hN : 0 < N) (a : HeatSeed N × (Tape)) : 1 ≤ heatTapeCost N a :=
  le_min hN (Nat.succ_pos _)

theorem heatTapeCost_le (a : HeatSeed N × (Tape)) : heatTapeCost N a ≤ N := min_le_left _ _

/-- A stopping certificate for every possible seed and tape. -/
theorem heatTape_stopped (s : HeatSeed N) (x y : Tape)
    (h : ∀ j < heatTapeCost N (s,x), x j = y j) :
    heatTapeCost N (s,y) = heatTapeCost N (s,x) ∧
    heatTapeScore N (s,y) = heatTapeScore N (s,x) := by
  change ∀ j < min N (heatFirst s x + 1), x j = y j at h
  have hx := heatFirst_le s x
  have hy := heatFirst_le s y
  have eq (m : ℕ) (hm : m ≤ min N (heatFirst s x+1)) :
      m ≤ heatFirst s y ↔ m ≤ heatFirst s x := by
    rw [← heatActive_iff,← heatActive_iff,heatActive_congr (N := N) (x := x) (y := y)
      (fun i (hi : i < m) => h i (hi.trans_le hm))]
  have he : heatFirst s y = heatFirst s x := by
    have h₀ := (eq (heatFirst s x) (by omega)).mpr le_rfl
    by_cases hlt : heatFirst s x < N
    · have h₁ := eq (heatFirst s x+1) (by omega)
      omega
    · omega
  simp only [heatTapeCost,heatTapeScore,he,true_and]
  by_cases hlt : heatFirst s x < N
  · rw [min_eq_right hlt] at h
    rw [heatHeads_congr h]
  · simp [hlt]

def heatTapePrefix (m : ℕ) (x : Tape) : Fin m → Bool := fun i => x i.val

theorem heatTapePrefix_pad (x : Tape) (m : ℕ) :
    ∀ j < m, x j = heatPad (heatTapePrefix m x) j := by
  intro j hj
  simp [heatPad,heatTapePrefix,hj]

theorem heatTapePrefix_measurable (m : ℕ) : Measurable (heatTapePrefix m) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

theorem measurable_heatTape (N : ℕ) :
    Measurable (heatTapeCost N) ∧ Measurable (heatTapeScore N) := by
  let cut := fun a : HeatSeed N × (Tape) => (a.1,heatTapePrefix N a.2)
  have hc : Measurable cut := measurable_fst.prodMk ((heatTapePrefix_measurable N).comp measurable_snd)
  let pad := fun a : HeatSeed N × (Fin N → Bool) => (a.1,heatPad a.2)
  have he (a : HeatSeed N × (Tape)) :
      heatTapeCost N (pad (cut a)) = heatTapeCost N a ∧
      heatTapeScore N (pad (cut a)) = heatTapeScore N a := by
    exact heatTape_stopped a.1 a.2 (heatPad (heatTapePrefix N a.2))
      (fun j hj => heatTapePrefix_pad a.2 N j (hj.trans_le (heatTapeCost_le a)))
  rw [← show (heatTapeCost N ∘ pad) ∘ cut = heatTapeCost N from funext (fun a => (he a).1),
    ← show (heatTapeScore N ∘ pad) ∘ cut = heatTapeScore N from funext (fun a => (he a).2)]
  exact ⟨(measurable_of_finite _).comp hc,(measurable_of_finite _).comp hc⟩

/-- Pathwise partition into natural exits and the unpaid cap event. -/
theorem heatTape_partition (g : ℝ × ℝ → ℝ) (s : HeatSeed N) (x : Tape) :
    g ((heatTapeCost N (s,x):ℝ),heatTapeScore N (s,x)) =
    (∑ j ∈ range N, if heatFirst s x = j then
      g ((j:ℝ)+1,heatPay (j+1) (heatHeads x (j+1)) (j+1-heatHeads x (j+1))) else 0) +
      (if N ≤ heatFirst s x then g (N,0) else 0) := by
  by_cases h : heatFirst s x < N
  · rw [sum_eq_single_of_mem (heatFirst s x) (mem_range.mpr h)
        (fun j _ hj => ite_eq_right (Ne.symm hj))]
    simp only [heatTapeCost,heatTapeScore,h,not_le.mpr h,min_eq_right (Nat.succ_le_of_lt h),↓reduceIte,
      Nat.cast_succ,add_zero]
  · rw [sum_eq_zero (fun j hj => ite_eq_right
        (show heatFirst s x ≠ j by have := mem_range.mp hj; omega))]
    simp only [heatTapeCost,heatTapeScore,h,le_of_not_gt h,min_eq_left (show N ≤ heatFirst s x+1
      by omega),↓reduceIte,zero_add]

end ThresholdHC.SharpConstants
end

/-!
# Integrating a finite observed prefix of the heat call

For a fixed prefix, the continuation decisions are determined by the
private seed. The joint cell is a measurable rectangle with probability
equal to the seed mass times the actual one-coin word probability.
-/
noncomputable section
namespace ThresholdHC.SharpConstants
open MeasureTheory Finset
open scoped Classical
open ThresholdHC.Tier6 (Gap)
local notation "Tape" => ℕ → Bool
variable {N : ℕ}

private theorem heatPrefix_eq {n : ℕ} (w : Fin n → Bool) (x : Tape) :
    heatTapePrefix n x = w ↔ ∀ j < n, x j = heatPad w j := by
  constructor
  · intro h
    rw [← h]
    exact heatTapePrefix_pad x n
  · intro h
    funext j
    simpa [heatTapePrefix,heatPad,j.isLt] using h j.val j.isLt

/-- Rectangle formula for any finite seed law and any tape law specified
by its prefix probabilities. -/
theorem seeded_prefix_integral
    (σ : Measure (HeatSeed N)) [IsProbabilityMeasure σ]
    (P : Measure (Tape)) [IsProbabilityMeasure P] (p : ℕ → ℕ → ℝ)
    (hw : ∀ k (u : Tape), P.real {x | ∀ j < k, x j = u j} = p k (heatHeads u k))
    (n : ℕ) (A : (Tape) → Set (HeatSeed N))
    (hA : ∀ x y, (∀ j < n, x j = y j) → A x = A y) (G : ℕ → ℕ → ℝ) :
    let ν := σ.prod P
    let L := fun a : HeatSeed N × (Tape) =>
      if a.1 ∈ A a.2 then G (heatHeads a.2 n) (n-heatHeads a.2 n) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = ∑ w : Fin n → Bool,
      let x := heatPad w
      let u := heatHeads x n
      σ.real (A x) * (p n u * G u (n-u)) := by
  classical
  intro ν L
  let T := fun w => {x | heatTapePrefix n x = w}
  let R := fun w => A (heatPad w) ×ˢ T w
  let V := fun (w : Fin n → Bool) => G (heatHeads (heatPad w) n) (n-heatHeads (heatPad w) n)
  let H := fun w => (R w).indicator (fun _ => V w)
  have ht (w) : MeasurableSet (T w) := (heatTapePrefix_measurable n) (measurableSet_singleton w)
  have hr (w) : MeasurableSet (R w) := ((Set.toFinite _).measurableSet).prod (ht w)
  have hi (w) : Integrable (H w) ν :=
    (integrable_const (V w) (μ := σ.prod P)).indicator (hr w)
  have he : L = (fun a => ∑ w, H w a) := by
    funext a
    rw [sum_eq_single (heatTapePrefix n a.2)]
    · have h := heatTapePrefix_pad a.2 n
      have hh := heatHeads_congr h
      have ht' : a.2 ∈ T (heatTapePrefix n a.2) := rfl
      simp only [H,R,V,L,Set.indicator,Set.mem_prod,ht',and_true,← hA _ _ h,← hh]
    · intro w _ hw
      have hnot : a ∉ R w := fun h => hw h.2.symm
      exact Set.indicator_of_notMem hnot _
    · simp
  rw [he]
  refine ⟨integrable_finsetSum _ (fun w _ => hi w),?_⟩
  rw [integral_finsetSum _ (fun w _ => hi w)]
  refine sum_congr rfl fun w _ => ?_
  have htm : P.real (T w) = p n (heatHeads (heatPad w) n) := by
    have e : T w = {x | ∀ j < n, x j = heatPad w j} := Set.ext (heatPrefix_eq w)
    rw [e]
    exact hw n (heatPad w)
  have hp : ν.real (R w) = σ.real (A (heatPad w)) * P.real (T w) := by
    rw [Measure.real,Measure.real,Measure.real]
    unfold ν R
    rw [Measure.prod_prod, ENNReal.toReal_mul]
  unfold H
  rw [integral_indicator (hr w),setIntegral_const,smul_eq_mul,hp,htm,mul_assoc]

variable (μ : Measure Gap) [IsProbabilityMeasure μ]
    {q : Gap → ℝ} (hm : Measurable q) (hq : ∀ d, q d ∈ Set.Icc (0:ℝ) 1)

include hm hq in
theorem heatTape_integral_prefix (n : ℕ) (A : (Tape) → Set (HeatSeed N))
    (hA : ∀ x y, (∀ j < n, x j = y j) → A x = A y) (G : ℕ → ℕ → ℝ) :
    let ν := (heatSeedLaw N).prod (binaryTapeLaw μ q)
    let L := fun a : HeatSeed N × (Tape) =>
      if a.1 ∈ A a.2 then G (heatHeads a.2 n) (n-heatHeads a.2 n) else 0
    Integrable L ν ∧
    (∫ a, L a ∂ν) = ∑ w : Fin n → Bool,
      let x := heatPad w
      let u := heatHeads x n
      (heatSeedLaw N).real (A x) * (wordLaw μ q n u * G u (n-u)) := by
  let _ := heatSeedLaw_probability N
  let _ := binaryTapeLaw_probability μ hm
  exact seeded_prefix_integral (heatSeedLaw N) (binaryTapeLaw μ q) (wordLaw μ q)
    (binaryTapeLaw_word μ hm hq) n A hA G

end ThresholdHC.SharpConstants
end
