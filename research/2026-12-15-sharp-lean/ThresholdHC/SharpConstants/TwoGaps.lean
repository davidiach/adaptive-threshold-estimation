import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ThresholdHC.SharpConstants.TreeDual

/-!
# Appendix B. Bayesian prefixes and the Bellman bound

The four possible latent coins, in order, have probabilities of the positive symbol
4/5, 1/5, 1, 0. Initially each has mass 1/4. We name the current majority symbol
positive (heads at a tie). The two outcomes remain distinguishable even if their
successor states coincide. See `bayes_more` and `bayes_less` for the one-step
likelihood identities, including the orientation change on leaving a tie.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.TwoGaps

def j : ℝ := 756 / 7769
def r : ℝ := Real.sqrt j
def z : ℝ := 2 * r - 3 / 5

theorem j_pos : 0 < j := by norm_num [j]

theorem r_sq : r ^ 2 = j := Real.sq_sqrt j_pos.le

theorem r_bounds : 0.31194522128 < r ∧ r < 0.31194522129 := by
  have h : 0 ≤ r := Real.sqrt_nonneg _
  have hs := r_sq
  unfold j at hs
  constructor <;> nlinarith

theorem z_bounds : 0 < z ∧ z < 1 / 10 := by
  unfold z
  constructor <;> linarith [r_bounds.1, r_bounds.2]

/-- A pure state with index n has seen n+1 equal symbols.
A mixed state has seen both symbols and has absolute imbalance k. -/
inductive State
  | fresh
  | pure (n : ℕ)
  | mixed (k : ℕ)

open State

def more : State → State
  | .fresh => .pure 0
  | .pure n => .pure (n+1)
  | .mixed k => .mixed (k+1)

def less : State → State
  | .fresh => .pure 0
  | .pure n => .mixed n
  | .mixed 0 => .mixed 1
  | .mixed (k+1) => .mixed k

def W (n : ℕ) : ℝ := 1 + (4 / 5 : ℝ) ^ n + (1 / 5 : ℝ) ^ n

def m (k : ℕ) : ℝ := ((4 : ℝ) ^ k - 1) / ((4 : ℝ) ^ k + 1)

def prob : State → ℝ
  | .fresh => 1 / 2
  | .pure n => W (n+2) / W (n+1)
  | .mixed k => (1 + 3 / 5 * m k) / 2

/-- Conditional expectation of any payoff on the four latent coins. -/
def post (s : State) (a b c d : ℝ) : ℝ :=
  match s with
  | .fresh => (a + b + c + d) / 4
  | .pure n => ((4 / 5 : ℝ) ^ (n+1) * a + (1 / 5 : ℝ) ^ (n+1) * b + c) / W (n+1)
  | .mixed k => ((4 : ℝ) ^ k * a + b) / ((4 : ℝ) ^ k + 1)

/-- Conditional expectation in the less frequent child, in the parent's orientation. -/
def afterLess (s : State) (a b c d : ℝ) : ℝ :=
  match s with
  | .fresh | .mixed 0 => post (less s) b a d c
  | _ => post (less s) a b c d

theorem W_pos (n : ℕ) : 0 < W n := by unfold W; positivity

theorem post_one (s : State) : post s 1 1 1 1 = 1 := by
  cases s with
  | fresh => norm_num [post]
  | pure n =>
    have h := W_pos (n+1)
    rw [post, div_eq_iff h.ne']
    unfold W
    ring
  | mixed k =>
    rw [post, div_eq_iff (by positivity)]
    ring

theorem bayes_more (s : State) (a b c d : ℝ) :
    prob s * post (more s) a b c d = post s (4 / 5 * a) (1 / 5 * b) c 0 := by
  cases s with
  | fresh => norm_num [post, more, prob, W]; ring
  | pure n =>
    simp only [post, more, prob]
    have h₁ := W_pos (n+1)
    have h₂ := W_pos (n+2)
    field_simp
    rw [pow_succ (4 / 5 : ℝ) (n+1), pow_succ (1 / 5 : ℝ) (n+1)]
    ring
  | mixed k =>
    simp only [post, more, prob, m, pow_succ]
    field_simp
    ring

theorem bayes_less (s : State) (a b c d : ℝ) :
    (1 - prob s) * afterLess s a b c d = post s (1 / 5 * a) (4 / 5 * b) 0 d := by
  cases s with
  | fresh => norm_num [afterLess, post, less, prob, W]; ring
  | pure n =>
    simp only [afterLess, post, less, prob]
    have h₁ := W_pos (n+1)
    field_simp
    simp only [W, pow_succ, div_pow, one_pow]
    ring
  | mixed k =>
    cases k with
    | zero => norm_num [afterLess, post, less, prob, m]; ring
    | succ k =>
      simp only [afterLess, post, less, prob, m, pow_succ]
      field_simp
      ring

/-- Signed posterior score along the current majority for direction (u,v). -/
def score (u v : ℝ) : State → ℝ
  | .fresh => 0
  | .pure n => (u * ((4 / 5 : ℝ) ^ (n+1) - (1 / 5 : ℝ) ^ (n+1)) + v) / W (n+1)
  | .mixed k => u * m k

theorem score_eq (u v : ℝ) (s : State) :
    score u v s = post s u (-u) v (-v) := by
  cases s <;> simp only [score, post, m] <;> ring

theorem m_range (k : ℕ) : 0 ≤ m k ∧ m k ≤ 1 := by
  have hp : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  unfold m
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem m_mono : Monotone m := by
  intro k l hkl
  have hp : (4 : ℝ) ^ k ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  unfold m
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem prob_range (s : State) : 0 ≤ prob s ∧ prob s ≤ 1 := by
  cases s with
  | fresh => norm_num [prob]
  | pure n =>
    rw [prob]
    refine ⟨div_nonneg (W_pos _).le (W_pos _).le, ?_⟩
    rw [div_le_iff₀ (W_pos _)]
    simp only [W, pow_succ _ (n+1)]
    linarith [show 0 ≤ (4 / 5 : ℝ) ^ (n+1) by positivity,
      show 0 ≤ (1 / 5 : ℝ) ^ (n+1) by positivity]
  | mixed k =>
    rw [prob]
    constructor <;> linarith [(m_range k).1, (m_range k).2]

theorem score_bound (s : State) (u v : ℝ) : |score u v s| ≤ |u| + |v| := by
  cases s with
  | fresh => rw [score, abs_zero]; positivity
  | mixed k =>
    rw [score, abs_mul, abs_of_nonneg (m_range k).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (m_range k).2).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  | pure n =>
    rw [score, abs_div, abs_of_pos (W_pos _), div_le_iff₀ (W_pos _)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hb := abs_sub_le ((4 / 5 : ℝ) ^ (n+1)) 0 ((1 / 5 : ℝ) ^ (n+1))
    have ht : |(4 / 5 : ℝ) ^ (n+1) - (1 / 5 : ℝ) ^ (n+1)| ≤
        (4 / 5 : ℝ) ^ (n+1) + (1 / 5 : ℝ) ^ (n+1) := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ (4 / 5 : ℝ) ^ (n+1)
        by positivity), abs_of_nonneg (show 0 ≤ (1 / 5 : ℝ) ^ (n+1) by positivity)] using hb
    refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left ht (abs_nonneg u)) _) ?_
    unfold W
    linarith [abs_nonneg u, show 0 ≤ |v| * (4 / 5 : ℝ) ^ (n+1) by positivity,
      show 0 ≤ |v| * (1 / 5 : ℝ) ^ (n+1) by positivity]

/-- At least two equal symbols have been seen. The chance of the first
opposite symbol is at most 2/21, by clearing denominators in W. -/
theorem first_change (n : ℕ) : 1 - prob (.pure (n+1)) ≤ 2 / 21 := by
  have hp : (4 / 5 : ℝ) ^ (n+2) ≤ (4 / 5 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hq : (1 / 5 : ℝ) ^ (n+2) ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [prob, sub_le_comm, le_div_iff₀ (W_pos _)]
  simp only [W, pow_succ _ (n+2)]
  linarith

theorem pure_nonneg (n : ℕ) : 0 ≤ score 1 z (.pure n) := by
  have hp : (1 / 5 : ℝ) ^ (n+1) ≤ (4 / 5 : ℝ) ^ (n+1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [score]
  exact div_nonneg (by linarith [z_bounds.1]) (W_pos _).le

theorem pure_upper (n : ℕ) : score 1 z (.pure (n+1)) ≤ 1 / 2 := by
  have hp : (4 / 5 : ℝ) ^ (n+2) ≤ (4 / 5 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [score, div_le_iff₀ (W_pos _)]
  unfold W
  linarith [z_bounds.2, show 0 ≤ (1 / 5 : ℝ) ^ (n+2) by positivity]

theorem pure_step (n : ℕ) :
    score 1 z (.pure (n+2)) ≤ score 1 z (.pure (n+1)) := by
  let s := State.pure (n+1)
  have hmart : prob s * score 1 z (.pure (n+2)) +
      (1 - prob s) * score 1 z (.mixed (n+1)) = score 1 z s := by
    rw [score_eq, score_eq, score_eq]
    change prob s * post (more s) 1 (-1) z (-z) +
      (1 - prob s) * afterLess s 1 (-1) z (-z) = _
    rw [bayes_more, bayes_less]
    simp only [s, post]
    ring
  have hm : 1 / 2 ≤ score 1 z (.mixed (n+1)) := by
    have hu := m_mono (show 1 ≤ n+1 by omega)
    rw [score, one_mul]
    exact le_trans (by norm_num [m]) hu
  have hs := mul_le_mul_of_nonneg_left ((pure_upper (n+1)).trans hm)
    (sub_nonneg.mpr (prob_range s).2)
  change _ ≤ score 1 z s
  linarith

def value : State → ℝ
  | .mixed 0 => 225 / 457
  | .mixed 1 => 4581 / 7769
  | s => score 1 z s ^ 2

theorem dominates (s : State) : score 1 z s ^ 2 ≤ value s := by
  cases s with
  | fresh | pure => exact le_rfl
  | mixed k =>
    match k with
    | 0 | 1 => norm_num [score, value, m]
    | _+2 => exact le_rfl

theorem mixed_le_one (k : ℕ) : value (.mixed k) ≤ 1 := by
  match k with
  | 0 | 1 => norm_num [value]
  | n+2 =>
    simp only [value, score, one_mul]
    exact pow_le_one₀ (m_range _).1 (m_range _).2

theorem one_flip : score 1 z (.pure 0) = r := by
  norm_num [score, z, W]

theorem agreement : score 1 z (.pure 1) = r / (21 / 25) := by
  norm_num [score, z, W]
  ring

/-- The super-solution holds at *every* prefix. For imbalance at least three,
the immediate squared score plus j already dominates the maximum value 1. -/
theorem bellman (s : State) :
    prob s * value (more s) + (1 - prob s) * value (less s) ≤ value s + j := by
  cases s with
  | fresh =>
    change (1 / 2 : ℝ) * score 1 z (.pure 0)^2 + (1 - 1 / 2) * score 1 z (.pure 0)^2 ≤ 0^2 + j
    rw [one_flip, r_sq]
    linarith
  | pure n =>
    cases n with
    | zero =>
      change prob (.pure 0) * score 1 z (.pure 1)^2 + (1 - prob (.pure 0)) * (225 / 457) ≤
        score 1 z (.pure 0)^2 + j
      rw [one_flip, agreement, div_pow, r_sq]
      norm_num [prob, W, j]
    | succ n =>
      let s := State.pure (n+1)
      have hp := prob_range s
      have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (pure_nonneg (n+2)) (pure_step n) 2) hp.1
      have hb := mul_le_mul_of_nonneg_left (mixed_le_one (n+1)) (sub_nonneg.mpr hp.2)
      have hc : 1 - prob s ≤ j := (first_change n).trans (by norm_num [j])
      have hd := mul_le_of_le_one_left (sq_nonneg (score 1 z s)) hp.2
      change prob s * score 1 z (.pure (n+2)) ^ 2 +
        (1 - prob s) * value (.mixed (n+1)) ≤ score 1 z s ^ 2 + j
      exact add_le_add (ha.trans hd) (hb.trans (by simpa using hc))
  | mixed k =>
    match k with
    | 0 | 1 | 2 => norm_num [prob, more, less, value, score, m, j]
    | n+3 =>
      have hm := m_mono (show 3 ≤ n+3 by omega)
      have hsq := pow_le_pow_left₀ (m_range 3).1 hm 2
      have hone : 1 ≤ value (.mixed (n+3)) + j := by
        simp only [value, score, one_mul]
        exact le_trans (by norm_num [m, j]) (add_le_add_left hsq j)
      have hp := prob_range (.mixed (n+3))
      have ha := mul_le_mul_of_nonneg_left (mixed_le_one (n+4)) hp.1
      have hb := mul_le_mul_of_nonneg_left (mixed_le_one (n+2)) (sub_nonneg.mpr hp.2)
      refine le_trans (add_le_add ha hb) ?_
      simpa using hone

end ThresholdHC.SharpConstants.TwoGaps
end

/-!
# Appendix B. The two stopping rules and the dual inequality

`program` is the conditional reward less future charges, maximized at finite
depth. The paired truncations of tree B give explicit lower bounds at *every*
depth 2n+2, before taking the limit in the geometric remainder. Combining A
and B yields a sharp quadratic inequality for *all* pairs of direction values.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.TwoGaps
open Filter Topology

def program (u v charge : ℝ) : ℕ → State → ℝ
  | 0, s => score u v s ^ 2
  | d+1, s => max (score u v s ^ 2)
      (prob s * program u v charge d (more s) +
        (1 - prob s) * program u v charge d (less s) - charge)

theorem program_stop (u v c : ℝ) (d : ℕ) (s : State) :
    score u v s ^ 2 ≤ program u v c d s := by
  cases d
  · exact le_rfl
  · exact le_max_left _ _

theorem program_continue (u v c : ℝ) (d : ℕ) (s : State) :
    prob s * program u v c d (more s) + (1 - prob s) * program u v c d (less s) - c ≤
      program u v c (d+1) s := le_max_right _ _

theorem program_upper (d : ℕ) (s : State) : program 1 z j d s ≤ value s := by
  induction d generalizing s with
  | zero => exact dominates s
  | succ d ih =>
    rw [program]
    refine max_le (dominates _) (sub_le_iff_le_add.mpr ?_)
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (ih _) (prob_range s).1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (prob_range s).2))) (bellman s)

/-- After the initial disagreement, tree B gives the following lower bound
with n further pairs allowed. The residual chance of timing out is (8/25)^n. -/
theorem paired_bound (u v c : ℝ) (n : ℕ) :
    ((u * (15 / 17)) ^ 2 - 50 / 17 * c) * (1 - (8 / 25 : ℝ)^n) ≤
      program u v c (n+n) (.mixed 0) := by
  induction n with
  | zero => norm_num [program, score, m]
  | succ n ih =>
    have h₀ := program_continue u v c (n+n+1) (.mixed 0)
    have h₁ := program_continue u v c (n+n) (.mixed 1)
    have h₂ := program_stop u v c (n+n) (.mixed 2)
    norm_num [prob, more, less, m, score] at h₀ h₁ h₂
    rw [show n.succ+n.succ = n+n+1+1 by omega, pow_succ (8 / 25 : ℝ) n]
    linarith only [h₀, h₁, h₂, ih]

theorem root_step (u v c : ℝ) (n : ℕ) :
    program u v c n (.pure 0) - c ≤ program u v c (n+1) .fresh := by
  have h := program_continue u v c n .fresh
  norm_num [more, less, prob] at h
  linarith only [h]

theorem treeA_bound (u v c : ℝ) (h : ∀ n : ℕ, program u v c (n+1) .fresh ≤ 0) :
    ((3 / 5 * u + v) / 2)^2 ≤ c := by
  have t := (root_step u v c 0).trans (h 0)
  norm_num [program, score, W] at t
  linarith only [t]

theorem treeB_bound (u v c : ℝ) (h : ∀ n : ℕ, program u v c (n+1) .fresh ≤ 0) :
    ((3 / 5 * u + v) / 2)^2 / (21 / 25) + 4 / 25 * (u * (15 / 17))^2 ≤
      (2 + 4 / 25 * (50 / 17)) * c := by
  have hs (n : ℕ) :
      ((3 / 5 * u + v) / 2)^2 / (21 / 25) +
        4 / 25 * (((u * (15 / 17)) ^ 2 - 50 / 17 * c) * (1 - (8 / 25 : ℝ)^n)) ≤
        2 * c := by
    have hc := (root_step u v c (n+n+1)).trans (h _)
    have h₀ := program_continue u v c (n+n) (.pure 0)
    have h₁ := program_stop u v c (n+n) (.pure 1)
    norm_num [score, prob, W, more, less] at h₀ h₁
    linarith only [hc, h₀, h₁, paired_bound u v c n]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 8 / 25 by norm_num) (by norm_num)
  have he : ((3 / 5 * u + v) / 2)^2 / (21 / 25) +
      4 / 25 * (((u * (15 / 17)) ^ 2 - 50 / 17 * c) * (1 - (0:ℝ))) ≤ 2 * c :=
    le_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub ht)))) (Eventually.of_forall hs)
  linarith only [he]

/-- Sharp upper bound on the dual ratio, before division. The two tree
inequalities yield a weighted sum of squares. The last slack is a positive
multiple of (d - r u)^2, where d is the one-flip posterior. -/
theorem quadratic_bound (u v c : ℝ) (h : ∀ n : ℕ, program u v c (n+1) .fresh ≤ 0) :
    j * ((u + v) / 2)^2 ≤ (r + 1 / 5)^2 * c := by
  let d := (3 / 5 * u + v) / 2
  have ha : d^2 ≤ c := treeA_bound u v c h
  have hb : d^2 / (21 / 25) + 4 / 25 * (u * (15 / 17))^2 ≤
      (2 + 4 / 25 * (50 / 17)) * c := treeB_bound u v c h
  have h₁ := mul_le_mul_of_nonneg_left ha
    (show 0 ≤ r - j / 5 / (4 / 25 * (15 / 17)^2) / (21 / 25) by
      unfold j; linarith only [r_bounds.1])
  have h₂ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ j / 5 / (4 / 25 * (15 / 17)^2) by norm_num [j])
  have hw : r * d^2 + j / 5 * u^2 ≤ (r + 1 / 5) * c := by
    unfold j at *
    linarith only [h₁, h₂]
  have h₃ := mul_le_mul_of_nonneg_left hw
    (show 0 ≤ r + 1 / 5 by linarith only [r_bounds.1])
  have eq : (r + 1 / 5) * (r * d^2 + j / 5 * u^2) =
      j * ((u + v) / 2)^2 + r / 5 * (d - r*u)^2 := by
    rw [← r_sq]
    unfold d
    ring
  rw [eq] at h₃
  have h₄ := mul_nonneg (show 0 ≤ r / 5 by linarith only [r_bounds.1])
    (sq_nonneg (d - r*u))
  linarith only [h₃, h₄]

end ThresholdHC.SharpConstants.TwoGaps
end

/-!
# Appendix B. The matching randomized estimator

We sum probabilities on the terminal words of the two rules. A takes one flip.
B takes pairs until the first agreeing pair. There are exactly two possible
orders of each disagreeing pair. After k such pairs the terminal score has
magnitude 15/17 if k > 0, and r/(21/25) otherwise. The derivation below
includes total mass, duration, and two score moments, for arbitrary sign laws.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.TwoGaps

/-- Expectation of a function of duration and score on one coin with heads
probability p. The first term corresponds to A, chosen with probability a. -/
def call (a p : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  a * (p * f 1 r + (1-p) * f 1 (-r)) +
  (1-a) * (p^2 * f 2 (r / (21/25)) + (1-p)^2 * f 2 (-(r / (21/25))) +
    2*p*(1-p) * ∑' k : ℕ, (2*p*(1-p))^k *
      (p^2 * f (4 + 2*k) (15/17) + (1-p)^2 * f (4 + 2*k) (-(15/17))))

/-- Equal gap masses, with positive-sign probabilities q and q' at the two gaps. -/
def population (a q q' : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  (q * call a (4/5) f + (1-q) * call a (1/5) f +
   q' * call a 1 f + (1-q') * call a 0 f) / 2

theorem call_eval (a p t : ℝ) (g : ℝ → ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    call a p (fun n y => t * n + g y) =
      a * (t + p * g r + (1-p) * g (-r)) +
      (1-a) * (2*t / (1-2*p*(1-p)) + p^2 * g (r / (21/25)) +
         (1-p)^2 * g (-(r / (21/25))) + 2*p*(1-p) / (1-2*p*(1-p)) *
           (p^2 * g (15/17) + (1-p)^2 * g (-(15/17)))) := by
  let b := 2*p*(1-p)
  have hb : 0 ≤ b := mul_nonneg (by positivity) (sub_nonneg.mpr hu)
  have hb' : b < 1 := by unfold b; nlinarith [sq_nonneg (2*p-1)]
  have he : p^2 + (1-p)^2 = 1-b := by unfold b; ring
  let C := p^2 * g (15/17) + (1-p)^2 * g (-(15/17))
  have hs : HasSum (fun k : ℕ => b^k *
      (p^2 * (t * (4 + 2*k) + g (15/17)) + (1-p)^2 * (t * (4 + 2*k) + g (-(15/17)))))
      ((4*t*(1-b) + C) * (1-b)⁻¹ + (2*t*(1-b)) * (b / (1-b)^2)) := by
    have h₀ := (hasSum_geometric_of_lt_one hb hb').mul_left (4*t*(1-b) + C)
    have h₁ := (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖b‖ < 1 by rw [Real.norm_of_nonneg hb]; exact hb')).mul_left (2*t*(1-b))
    convert h₀.add h₁ using 1
    funext k
    simp only [← he, C]
    ring
  unfold call
  rw [hs.tsum_eq]
  have hb₀ : 0 < 1 - 2*p*(1-p) := sub_pos.mpr hb'
  unfold b C
  generalize hx : 1 - 2*p*(1-p) = x at hb₀ ⊢
  field_simp
  rw [← hx]
  ring

def work (a : ℝ) : ℝ := a + (1-a) * (2 + 4/25 * (50/17))

def smallMean (a : ℝ) : ℝ := a * (3/5*r) +
  (1-a) * (3/5 * (r/(21/25)) + 8/25 * (15/17)^2)

def largeMean (a : ℝ) : ℝ := a*r + (1-a)*(r/(21/25))

/-- The expected value of a polynomial in the score and a charge on duration. -/
theorem population_eval (a q q' t c₀ c₁ c₂ : ℝ) :
    population a q q' (fun n y => t*n + (c₀ + c₁*y + c₂*y^2)) =
      t * work a + c₀ + c₁ * ((2*q-1)*smallMean a + (2*q'-1)*largeMean a)/2 +
        c₂ * j * work a := by
  unfold population
  rw [call_eval a (4/5) t (fun y => c₀ + c₁*y + c₂*y^2) (by norm_num) (by norm_num),
      call_eval a (1/5) t (fun y => c₀ + c₁*y + c₂*y^2) (by norm_num) (by norm_num),
      call_eval a 1 t (fun y => c₀ + c₁*y + c₂*y^2) (by norm_num) (by norm_num),
      call_eval a 0 t (fun y => c₀ + c₁*y + c₂*y^2) (by norm_num) (by norm_num)]
  norm_num [work, smallMean, largeMean]
  ring_nf
  simp only [r_sq, j]
  ring

/-- The weight c/(a+c) of Appendix B, written using the two mean differences. -/
def weight : ℝ :=
  (smallMean 0 - largeMean 0) /
    ((largeMean 1 - smallMean 1) + (smallMean 0 - largeMean 0))

theorem differences :
    0 < largeMean 1 - smallMean 1 ∧ 0 < smallMean 0 - largeMean 0 := by
  norm_num [smallMean, largeMean]
  constructor <;> linarith only [r_bounds.1, r_bounds.2]

theorem weight_range : 0 < weight ∧ weight < 1 := by
  have ha := differences.1
  have hb := differences.2
  unfold weight
  refine ⟨div_pos hb (add_pos ha hb), ?_⟩
  rw [div_lt_iff₀ (add_pos ha hb)]
  linarith

theorem calibrates : smallMean weight = largeMean weight := by
  have hd := add_pos differences.1 differences.2
  have he : weight * ((largeMean 1 - smallMean 1) + (smallMean 0 - largeMean 0)) =
      smallMean 0 - largeMean 0 := div_mul_cancel₀ _ hd.ne'
  unfold smallMean largeMean at he ⊢
  linarith only [he]

theorem positive_mean : 0 < largeMean weight := by
  have hr : 0 < r := by linarith only [r_bounds.1]
  have hw := weight_range.1
  have hw' := sub_pos.mpr weight_range.2
  unfold largeMean
  positivity

theorem calibration_identity : largeMean weight * (r+1/5) = j * work weight := by
  have he : (smallMean weight + z * largeMean weight)/2 = j * work weight := by
    unfold smallMean largeMean z work
    ring_nf
    simp only [r_sq, j]
    ring
  rw [calibrates, z] at he
  linarith only [he]

theorem calibrated_eval (q q' t c₀ c₁ c₂ : ℝ) :
    population weight q q' (fun n y => t*n + (c₀ + c₁*y + c₂*y^2)) =
      t * work weight + c₀ + c₁ * (q+q'-1) * largeMean weight + c₂ * j * work weight := by
  rw [population_eval, calibrates]
  ring

theorem terminal_mass (q q' : ℝ) : population weight q q' (fun _ _ => 1) = 1 := by
  simpa using calibrated_eval q q' 0 1 0 0

theorem expected_work (q q' : ℝ) : population weight q q' (fun n _ => n) = work weight := by
  simpa using calibrated_eval q q' 1 0 0 0

theorem unbiased (q q' : ℝ) :
    population weight q q' (fun _ y => 1/2 + y/(2*largeMean weight)) = (q+q')/2 := by
  have hp := positive_mean
  have he := calibrated_eval q q' 0 (1/2) (2*largeMean weight)⁻¹ 0
  simp only [zero_mul, zero_add, add_zero, inv_mul_eq_div] at he
  rw [he]
  field_simp
  ring

theorem variance (q q' : ℝ) :
    population weight q q' (fun _ y => (1/2 + y/(2*largeMean weight) - (q+q')/2)^2) =
      j * work weight / (4 * largeMean weight^2) - ((q+q'-1)/2)^2 := by
  have hp := positive_mean
  have he := calibrated_eval q q' 0 (((q+q'-1)/2)^2)
    (-(q+q'-1)/(2*largeMean weight)) (1/(4*largeMean weight^2))
  refine Eq.trans ?_ (he.trans ?_)
  · congr 1
    funext n y
    field_simp
    ring
  · field_simp
    ring

/-- The fair-sign law maximizes variance. Work is independent of the sign law. -/
theorem product_exact :
    (∀ q q' : ℝ, population weight q q'
      (fun _ y => (1/2 + y/(2*largeMean weight) - (q+q')/2)^2) ≤
      j * work weight / (4 * largeMean weight^2)) ∧
    population weight (1/2) (1/2)
      (fun _ y => (1/2 + y/(2*largeMean weight) - (1/2+1/2)/2)^2) * work weight =
       (r+1/5)^2 / (4*j) := by
  constructor
  · intro q q'
    rw [variance]
    exact sub_le_self _ (sq_nonneg _)
  · rw [variance, show ((1/2 + 1/2 - 1)/2 : ℝ) = 0 by norm_num, zero_pow (by decide : 2 ≠ 0),
      sub_zero]
    have hp := positive_mean
    have hj := j_pos
    have hs := congrArg (fun x : ℝ => x^2) calibration_identity
    field_simp
    linarith only [hs]

end ThresholdHC.SharpConstants.TwoGaps
end

/-!
# Appendix B. From the Bayesian recursion to arbitrary ordered stopping trees

We keep the full four-component unnormalized likelihood at each word. Its
agreement with the conditional recursion is preserved by both children,
possibly exchanging the signs. This identifies the Bellman values including
their prefix masses, without any restriction to count-based stopping rules.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.TwoGaps
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)
open ThresholdHC.StoppingProgram

def small : Gap := ⟨3 / 10, by norm_num⟩
def large : Gap := ⟨1 / 2, by norm_num⟩

def law : Measure Gap :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac small + (2⁻¹ : ℝ≥0∞) • Measure.dirac large

instance law_probability : IsProbabilityMeasure law :=
  ⟨by simp [law, ENNReal.inv_two_add_inv_two]⟩

theorem integral_law (f : Gap → ℝ) :
    ∫ d, f d ∂law = (f small + f large) / 2 := by
  have ha : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac small) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hb : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac large) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [law, integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem inverse_moment : ∫ d, (d : ℝ)⁻¹ ∂law = 8 / 3 := by
  rw [integral_law]
  norm_num [small, large]

/-- Word probability times conditional payoff, in absolute orientation. -/
def raw (n k : ℕ) (a b c d : ℝ) : ℝ :=
  ((a+b) * wordMass n k small + (a-b) * wordSigned n k small +
   (c+d) * wordMass n k large + (c-d) * wordSigned n k large) / 4

theorem raw_children {n k : ℕ} (hk : k ≤ n) (a b c d : ℝ) :
    raw (n+1) k a b c d = raw n k (1/5*a) (4/5*b) 0 d ∧
    raw (n+1) (k+1) a b c d = raw n k (4/5*a) (1/5*b) c 0 := by
  obtain ⟨ha, hb, hc, hd⟩ := word_children n k hk small
  obtain ⟨he, hf, hg, hh⟩ := word_children n k hk large
  simp only [raw, ha, hb, hc, hd, he, hf, hg, hh]
  simp only [small, large]
  constructor <;> ring

/-- Agreement up to reversal of the two signs at each gap. -/
def Agrees (n k : ℕ) (s : State) (p : ℝ) : Prop :=
  (∀ a b c d, raw n k a b c d = p * post s a b c d) ∨
  (∀ a b c d, raw n k a b c d = p * post s b a d c)

theorem agrees_root : Agrees 0 0 .fresh 1 := by
  left
  intro a b c d
  simp [raw, wordMass, wordSigned, post, add_assoc]

variable {n k : ℕ} {s : State} {p : ℝ}

theorem Agrees.mass (H : Agrees n k s p) : wordProb law n k = p := by
  have he : raw n k 1 1 1 1 = p := by
    rcases H with h|h <;> simpa only [post_one, mul_one] using h 1 1 1 1
  rw [wordProb, integral_law, ← he, raw]
  ring

theorem Agrees.reward (H : Agrees n k s p) (h : Gap → ℝ) :
    wordReward law h n k = p * score (h small) (h large) s ^ 2 := by
  let u := h small
  let v := h large
  have hi : (∫ d, wordSigned n k d * h d ∂law) ^ 2 =
      (p * score u v s) ^ 2 := by
    rw [integral_law, score_eq]
    change ((wordSigned n k small * u + wordSigned n k large * v) / 2) ^ 2 = _
    rcases H with hf|hb
    · rw [← hf, raw]
      ring
    · rw [← hb (-u) u (-v) v, raw]
      ring
  rw [wordReward, hi, H.mass]
  change (p * score u v s) ^ 2 / p = p * score u v s ^ 2
  by_cases hp : p = 0
  · simp [hp]
  · field_simp

private theorem agrees_afterLess
    (H : (∀ a b c d, raw n k a b c d = p * afterLess s a b c d) ∨
         (∀ a b c d, raw n k a b c d = p * afterLess s b a d c)) :
    Agrees n k (less s) p := by
  cases s with
  | fresh => exact H.symm
  | pure => exact H
  | mixed k =>
    cases k with
    | zero => exact H.symm
    | succ => exact H

theorem Agrees.children (H : Agrees n k s p) (hk : k ≤ n) :
    (Agrees (n+1) k (less s) (p * (1 - prob s)) ∧
      Agrees (n+1) (k+1) (more s) (p * prob s)) ∨
    (Agrees (n+1) k (more s) (p * prob s) ∧
      Agrees (n+1) (k+1) (less s) (p * (1 - prob s))) := by
  rcases H with h|h
  · left
    constructor
    · apply agrees_afterLess
      left
      intro a b c d
      rw [(raw_children hk a b c d).1, h, mul_assoc, bayes_less]
    · left
      intro a b c d
      rw [(raw_children hk a b c d).2, h, mul_assoc, bayes_more]
  · right
    constructor
    · right
      intro a b c d
      rw [(raw_children hk a b c d).1, h, mul_assoc, bayes_more]
    · apply agrees_afterLess
      right
      intro a b c d
      rw [(raw_children hk a b c d).2, h, mul_assoc, bayes_less]

theorem Agrees.bellman_eq (h : Gap → ℝ) (c : ℝ) (d : ℕ) (H : Agrees n k s p) (hk : k ≤ n) :
    StoppingProgram.bellman (wordReward law h) (wordProb law) c d n k =
      p * program (h small) (h large) c d s := by
  induction d generalizing n k s p with
  | zero => exact H.reward h
  | succ d ih =>
    have hp : 0 ≤ p := H.mass ▸ wordProb_nonneg law n k
    rw [StoppingProgram.bellman, program, mul_max_of_nonneg _ _ hp, H.reward, H.mass]
    congr 1
    rcases H.children hk with ⟨ha, hb⟩|⟨ha, hb⟩ <;>
      rw [ih ha (by omega), ih hb (by omega)] <;> ring

theorem root_identity (h : Gap → ℝ) (c : ℝ) (d : ℕ) :
    max 0 (rootBellman (wordReward law h) (wordProb law) c d) =
      program (h small) (h large) c (d+1) .fresh := by
  have he := Agrees.bellman_eq h c (d+1) agrees_root le_rfl
  rw [one_mul, StoppingProgram.bellman, agrees_root.reward, agrees_root.mass,
    score, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_one] at he
  exact he

theorem program_at_J {h : Gap → ℝ} {M : ℝ} (hb : ∀ d, |h d| ≤ M) (d : ℕ) :
    program (h small) (h large) (oneCoinJ law h) (d+1) .fresh ≤ 0 := by
  rw [← root_identity]
  obtain ⟨t, ht⟩ := (rootBellman_maximum (wordReward law h) (wordProb law) (oneCoinJ law h) d).2
  exact max_le le_rfl (ht ▸ sub_nonpos.mpr
    ((div_le_iff₀ (rootWork_pos law d t)).mp (oneCoinJ_ge law hb d t)))

theorem chosen_upper (h : Gap → ℝ) (hs : h small = 1) (hl : h large = z) :
    oneCoinJ law h ≤ j := by
  let : Nonempty ((N : ℕ) × (StopTree N × StopTree N)) := ⟨⟨0, (), ()⟩⟩
  apply ciSup_le
  rintro ⟨d,t⟩
  apply (div_le_iff₀ (rootWork_pos law d t)).mpr
  apply sub_nonpos.mp
  refine ((rootBellman_maximum (wordReward law h) (wordProb law) j d).1 t).trans ?_
  refine le_trans (le_max_right (0:ℝ) _) ?_
  rw [root_identity, hs, hl]
  exact (program_upper (d+1) .fresh).trans (by norm_num [value, score])

end ThresholdHC.SharpConstants.TwoGaps
end

/-!
# Appendix B. Exact price of two hidden gaps

The dual uses all bounded stopping trees and all bounded measurable directions.
The lower bound uses the particular direction (1,z). The upper bound quantifies
over every bounded measurable direction and uses the paired stopping rules.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.TwoGaps
open MeasureTheory
open scoped ENNReal
open ThresholdHC.Tier6 (Gap)

def direction (d : Gap) : ℝ := if d = small then 1 else z

theorem direction_measurable : Measurable direction := by
  exact Measurable.ite (measurableSet_singleton small) measurable_const measurable_const

theorem direction_bound (d : Gap) : |direction d| ≤ 1 := by
  unfold direction
  split
  · simp
  · rw [abs_of_pos z_bounds.1]
    linarith [z_bounds.2]

theorem direction_values : direction small = 1 ∧ direction large = z := by
  have hn : large ≠ small := by
    intro he
    have := congrArg Subtype.val he
    norm_num [small, large] at this
  simp [direction, hn]

theorem direction_mean : ∫ d, direction d ∂law = r + 1 / 5 := by
  rw [integral_law, direction_values.1, direction_values.2, z]
  ring

/-- All bounded deterministic stopping trees are covered, with no depth limit
on the supremum. The one-flip tree realizes the optimum in this direction. -/
theorem information_exact : oneCoinJ law direction = j := by
  apply le_antisymm (chosen_upper direction direction_values.1 direction_values.2)
  have he := treeA_bound _ _ _ (program_at_J direction_bound)
  rw [direction_values.1, direction_values.2, z] at he
  linarith only [he, r_sq]

theorem dual_upper {h : Gap → ℝ} {M : ℝ} (hb : ∀ d, |h d| ≤ M) :
    ENNReal.ofReal ((∫ d, h d ∂law)^2) / (4 * ENNReal.ofReal (oneCoinJ law h)) ≤
      ENNReal.ofReal ((r + 1 / 5)^2 / (4 * j)) := by
  have hq := quadratic_bound _ _ _ (program_at_J hb)
  rw [integral_law]
  by_cases h0 : oneCoinJ law h ≤ 0
  · have hs : ((h small + h large) / 2)^2 ≤ 0 := by
      exact nonpos_of_mul_nonpos_right
        (hq.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h0)) j_pos
    rw [ENNReal.ofReal_of_nonpos hs, ENNReal.zero_div]
    exact bot_le
  · have hp := lt_of_not_ge h0
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) (mul_pos (by norm_num) j_pos)]
    linarith only [hq]

/-- Equation (example) of Appendix B for the common one-coin dual. -/
theorem dual_exact : oneCoinDual law = ENNReal.ofReal ((r + 1 / 5)^2 / (4 * j)) := by
  apply le_antisymm
  · apply iSup_le
    intro h
    obtain ⟨M, hb⟩ := h.property.2
    exact dual_upper hb
  · let h : {h : Gap → ℝ // Measurable h ∧ ∃ M : ℝ, ∀ d, |h d| ≤ M} :=
      ⟨direction, direction_measurable, 1, direction_bound⟩
    unfold oneCoinDual
    refine le_trans ?_ (le_iSup _ h)
    change _ ≤ ENNReal.ofReal ((∫ d, direction d ∂law)^2) /
      (4 * ENNReal.ofReal (oneCoinJ law direction))
    rw [information_exact, direction_mean,
      ENNReal.ofReal_div_of_pos (mul_pos (by norm_num : (0:ℝ) < 4) j_pos),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4), ENNReal.ofReal_ofNat]

/-- Certified decimal intervals for the optimum and its ratio to the
free-inspection benchmark. -/
theorem numerical_bounds :
    let C := (oneCoinDual law).toReal
    let I := ∫ d, (d : ℝ)⁻¹ ∂law
    0.67333365 < C ∧ C < 0.67333366 ∧
    1.5150007 < 16 * C / I^2 ∧ 16 * C / I^2 < 1.5150008 := by
  rw [dual_exact, ENNReal.toReal_ofReal (by have := j_pos; positivity), inverse_moment]
  have hs := r_sq
  unfold j at *
  norm_num
  constructor
  · linarith only [r_bounds.1, hs]
  constructor
  · linarith only [r_bounds.2, hs]
  constructor <;> linarith only [r_bounds.1, r_bounds.2, hs]

/-- At every sign law the terminal probabilities sum to one, the same finite
mean work suffices, and the estimator has the target expectation. The largest
variance times this common work is exactly the dual. -/
theorem matching_estimator :
    (∀ q q' : ℝ, population weight q q' (fun _ _ => 1) = 1 ∧
      population weight q q' (fun n _ => n) = work weight ∧
      population weight q q' (fun _ y => 1/2 + y/(2*largeMean weight)) = (q+q')/2) ∧
    IsGreatest {v : ℝ | ∃ q ∈ Set.Icc (0:ℝ) 1, ∃ q' ∈ Set.Icc (0:ℝ) 1,
      v = population weight q q'
        (fun _ y => (1/2 + y/(2*largeMean weight) - (q+q')/2)^2) * work weight}
      (oneCoinDual law).toReal := by
  refine ⟨fun q q' => ⟨terminal_mass q q', expected_work q q', unbiased q q'⟩, ?_⟩
  rw [dual_exact, ENNReal.toReal_ofReal (by have := j_pos; positivity)]
  constructor
  · exact ⟨1/2, by norm_num, 1/2, by norm_num, product_exact.2.symm⟩
  · rintro _ ⟨q, _, q', _, rfl⟩
    rw [← product_exact.2]
    have hw : 0 ≤ work weight := by
      have ha := weight_range.1
      have hb := sub_pos.mpr weight_range.2
      unfold work
      positivity
    apply mul_le_mul_of_nonneg_right _ hw
    refine le_trans (product_exact.1 q q') ?_
    rw [variance]
    norm_num

end ThresholdHC.SharpConstants.TwoGaps
end
