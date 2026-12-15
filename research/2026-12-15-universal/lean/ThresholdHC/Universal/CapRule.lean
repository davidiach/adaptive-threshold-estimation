import ThresholdHC.Universal.CapFlow
import ThresholdHC.Universal.LikelihoodTransfer
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Repeated balance sampling with an arbitrary predictable cap

A controller chooses a new cap by lottery after each completed call.
The fair reference table is computed from its choices alone. The table
is sufficient for the two-gap family, including the final partial call.
-/
noncomputable section
namespace ThresholdHC.Universal.CapRule
open Finset Likelihood CapFlow Filter
open scoped Topology

/-- A finite nonnegative measure with possibly repeated rows. -/
structure Rows (α : Type) where
  ι : Type
  s : Finset ι
  w : ι → ℝ
  val : ι → α
  hw : ∀ i ∈ s, 0 ≤ w i

namespace Rows
variable {α β : Type}

def eval (b : Rows α) (f : α → ℝ) : ℝ := ∑ i ∈ b.s, b.w i * f (b.val i)

def bind (b : Rows α) (c : α → Rows β) : Rows β where
  ι := Σ i : b.ι, (c (b.val i)).ι
  s := b.s.sigma (fun i => (c (b.val i)).s)
  w := fun i => b.w i.1 * (c (b.val i.1)).w i.2
  val := fun i => (c (b.val i.1)).val i.2
  hw := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_sigma.mp hi
    exact mul_nonneg (b.hw _ hl) ((c _).hw _ hr)

theorem bind_eval (b : Rows α) (c : α → Rows β) (f : β → ℝ) :
    (b.bind c).eval f = b.eval (fun a => (c a).eval f) := by
  simp only [bind, eval, sum_sigma, mul_sum, mul_assoc]

def plus (a b : Rows α) : Rows α where
  ι := a.ι ⊕ b.ι
  s := a.s.disjSum b.s
  w := Sum.elim a.w b.w
  val := Sum.elim a.val b.val
  hw := by
    rintro (i|i) hi
    · exact a.hw i (by simpa using hi)
    · exact b.hw i (by simpa using hi)

theorem plus_eval (a b : Rows α) (f : α → ℝ) :
    (a.plus b).eval f = a.eval f + b.eval f := by
  simp only [plus, eval, sum_disjSum, Sum.elim_inl, Sum.elim_inr]

def single (x : α) (w : ℝ) (hw : 0 ≤ w) : Rows α :=
  ⟨Unit, {()}, fun _ => w, fun _ => x, fun _ _ => hw⟩

theorem single_eval (x : α) (w : ℝ) (hw : 0 ≤ w) (f : α → ℝ) :
    (single x w hw).eval f = w * f x := by simp [single, eval]

def lottery (l : Lottery) (g : ℕ → α) : Rows α :=
  ⟨ℕ,l.s,l.w,g,l.hw⟩

def live (a : Rows α) := a.s.filter (fun i => 0 < a.w i)

theorem positive (a : Rows α) (i) (hi : i ∈ a.live) : 0 < a.w i := (mem_filter.mp hi).2

theorem live_eval (a : Rows α) (f : α → ℝ) :
    ∑ i ∈ a.live, a.w i * f (a.val i) = a.eval f := by
  refine sum_subset (filter_subset _ _) ?_
  intro i hi he
  have hn : ¬ 0 < a.w i := fun h => he (mem_filter.mpr ⟨hi,h⟩)
  rw [le_antisymm (not_lt.mp hn) (a.hw i hi), zero_mul]

end Rows

/-- Slots are indexed by the last flip of a completed call, starting at
zero. Slots with no completion contain zero counts. The cap choices are
retained too. A cap of one is encoded by zero. -/
structure History where
  extra : ℕ
  age : ℕ
  N : ℕ → ℕ
  K : ℕ → ℕ
  caps : ℕ → ℕ

structure Rule where
  first : Lottery
  choose : ℕ → History → ℕ → Lottery

def put (v : ℕ → ℕ) (t n : ℕ) : ℕ → ℕ := fun i => if i = t then n else v i

theorem density_put (r : ℝ) (N K : ℕ → ℕ) (t n k : ℕ) :
    density (t+1) (put N t n) (put K t k) (1/10) r 0 =
      density t N K (1/10) r 0 * mix (word r n k) := by
  rw [density_zero, density_zero, prod_range_succ]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [put, (mem_range.mp hi).ne]
  · simp [put]

def History.toCall (r : ℝ) (t : ℕ) (x : History) : Call :=
  ⟨x.extra, x.age, density t x.N x.K (1/10) r 0, density t x.N x.K (1/10) (-r) 0⟩

def History.fresh (l : ℕ) : History := ⟨l,0,0,0,put 0 0 l⟩

def History.advance (t : ℕ) (x : History) : History :=
  ⟨x.extra-1,x.age+1,put x.N t 0,put x.K t 0,x.caps⟩

def History.restart (t : ℕ) (x : History) (k l : ℕ) : History :=
  ⟨l,0,put x.N t (x.age+1),put x.K t k,put x.caps (t+1) l⟩

theorem call_fresh (r : ℝ) (l : ℕ) : (History.fresh l).toCall r 0 = ⟨l,0,1,1⟩ := by
  simp [History.fresh, History.toCall, density]

theorem call_advance (r : ℝ) (t : ℕ) (x : History) :
    (x.advance t).toCall r (t+1) = (x.toCall r t).advance := by
  simp only [History.advance, History.toCall, Call.advance, density_put]
  norm_num [mix, word]

theorem call_restart (r : ℝ) (t : ℕ) (x : History) (k l : ℕ) :
    (x.restart t k l).toCall r (t+1) = (x.toCall r t).restart r k l := by
  simp only [History.restart, History.toCall, Call.restart, density_put]


theorem incoming_nonneg (n k : ℕ) : 0 ≤ incoming n k := by
  unfold incoming
  split <;> have := mass_nonneg n k <;> have := mass_nonneg n (k-1) <;> positivity

def stopped (x : History) (k : ℕ) :=
  incoming x.age k * (1 - if x.extra = 0 then 0 else keep (x.age+1) k)

theorem stopped_nonneg (x : History) (k : ℕ) : 0 ≤ stopped x k := by
  apply mul_nonneg (incoming_nonneg _ _)
  apply sub_nonneg.mpr
  split
  · norm_num
  unfold keep
  have hn : 0 < ((x.age+1:ℕ):ℝ)^2 := by positivity
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

def stoppedRows (x : History) : Rows ℕ :=
  ⟨ℕ,range (x.age+2),stopped x,id,fun i _ => stopped_nonneg x i⟩

def Rule.branch (p : Rule) (t : ℕ) (x : History) : Rows History :=
  (Rows.single (x.advance t) (if x.extra = 0 then 0 else 1)
    (by split <;> norm_num)).plus
    ((stoppedRows x).bind (fun k => Rows.lottery (p.choose t x k) (x.restart t k)))

def Rule.population (p : Rule) : ℕ → Rows History
  | 0 => Rows.lottery p.first History.fresh
  | t+1 => (p.population t).bind (p.branch t)

def frame (r : ℝ) (t : ℕ) (b : Rows History) : Frame :=
  ⟨b.ι,b.live,b.w,fun i => (b.val i).toCall r t,b.positive⟩

theorem frame_eval (r : ℝ) (t : ℕ) (b : Rows History) (f : Call → ℝ) :
    (frame r t b).eval f = b.eval (fun x => f (x.toCall r t)) :=
  b.live_eval (fun x => f (x.toCall r t))

theorem branch_eval (p : Rule) (r : ℝ) (t : ℕ) (x : History) (f : Call → ℝ) :
    (p.branch t x).eval (fun y => f (y.toCall r (t+1))) =
      update r (x.toCall r t) (p.choose t x) f := by
  rw [Rule.branch, Rows.plus_eval, Rows.single_eval, Rows.bind_eval, update]
  congr 1
  · rw [call_advance]
    simp only [History.toCall]
    by_cases h : x.extra = 0 <;> simp [h]
  · simp only [Rows.eval, Rows.lottery, stoppedRows, id_eq, call_restart, Lottery.mean, stopped]
    rfl

/-- No hypothesis on the selected caps or on the final estimator is needed. -/
def Rule.process (p : Rule) (r : ℝ) (m : ℕ) : Process r m where
  stage := fun t => frame r t (p.population t)
  start := by
    intro i _
    exact ⟨i, call_fresh r i⟩
  total := by
    change ∑ i ∈ (p.population 0).live, (p.population 0).w i = 1
    have e := (p.population 0).live_eval (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    simp only [Rule.population, Rows.lottery, Rows.eval, mul_one, p.first.total]
  step := by
    intro t _
    refine ⟨fun i => p.choose t ((p.population t).val i), ?_⟩
    intro f
    rw [frame_eval, Rule.population, Rows.bind_eval]
    simp only [branch_eval]
    exact ((p.population t).live_eval
      (fun x => update r (x.toCall r t) (p.choose t x) f)).symm

/-- Record the last call even if it is unfinished. Its flag and all earlier
coin identities may enter the terminal decision through conditional moments. -/
structure EndRow where
  state : History
  heads : ℕ

def lastRows (x : History) : Rows EndRow :=
  ⟨ℕ,range (x.age+2),incoming x.age,fun k => ⟨x,k⟩,fun i _ => incoming_nonneg _ i⟩

def Rule.table (p : Rule) (m : ℕ) := (p.population (m-1)).bind lastRows

def EndRow.N (m : ℕ) (x : EndRow) := put x.state.N (m-1) (x.state.age+1)
def EndRow.K (m : ℕ) (x : EndRow) := put x.state.K (m-1) x.heads

def EndRow.ratio (m : ℕ) (r : ℝ) (x : EndRow) :=
  density m (x.N m) (x.K m) (1/10) r 0

theorem terminal_eval (p : Rule) (r : ℝ) {m : ℕ} (hm : 0 < m) (f : Test) :
    Frame.read r ((p.process r m).stage m) f =
      (p.table m).eval (fun x => f (x.ratio m r) (x.ratio m (-r))) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change Frame.read r (frame r (t+1) (p.population (t+1))) f = _
  rw [Frame.read, frame_eval, Rule.population, Rows.bind_eval, Rule.table, Nat.succ_sub_one,
    Rows.bind_eval]
  apply congrArg (p.population t).eval
  funext x
  rw [branch_eval p r t x (fun y => y.read r f), update_read, later_eq]
  simp only [Rows.eval, lastRows, EndRow.ratio, EndRow.N, EndRow.K, Nat.succ_sub_one, density_put]
  rfl


/-- Conditional output moments for a common rule. The terminal estimate may
depend on the entire history. The four testing laws have the same conditional
distribution given a row since their likelihoods are constant within it. -/
structure Report where
  mean : EndRow → ℝ
  second : EndRow → ℝ
  feasible : ∀ x, mean x ^ 2 ≤ second x

def loss (p : Rule) (m : ℕ) (y : Report) (δ r η θ : ℝ) : ℝ :=
  let b := p.table m
  risk2 m b.live b.w (fun i => (b.val i).N m) (fun i => (b.val i).K m)
    (fun i => y.mean (b.val i)) (fun i => y.second (b.val i)) δ r η θ

def floorBound (m : ℕ) : ℝ := if 4096 ≤ m then 0.5033 else 0.5031

/-- For every cap controller, all sufficiently small positive η give an
obstruction using one of four experiments with strictly positive gaps. -/
theorem obstruction (p : Rule) (y : Report) {m : ℕ} (hm : 256 ≤ m)
    {B r : ℝ} (hB : (m:ℝ) ≤ B) (hr : 0 < r) (hrm : (m:ℝ)*r^2 = 16) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), η < r ∧ ∃ δ : ℝ, (δ = 0 ∨ δ = 1/10) ∧
      floorBound m * modulus B δ r η <
      max (Real.sqrt (loss p m y δ r η 1)) (Real.sqrt (loss p m y δ (-r) (-η) 0)) := by
  let b := p.table m
  have hr' : r^2 < 1 := by
    have hmr : (256:ℝ) ≤ m := by exact_mod_cast hm
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (m:ℝ))
    linarith
  have hc : 0 ≤ floorBound m := by unfold floorBound; split <;> norm_num
  apply transfer_moments hB hr hr' hrm hc b.live b.w
    (fun i => (b.val i).N m) (fun i => (b.val i).K m)
    (fun i => y.mean (b.val i)) (fun i => y.second (b.val i))
    (fun i hi => (b.positive i hi).le) (fun _ _ => y.feasible _)
  apply weighted_risk (p.process r m) hm hrm b.live b.w
    (fun i => (b.val i).ratio m r) (fun i => (b.val i).ratio m (-r)) b.positive
  intro f
  rw [terminal_eval p r (by omega : 0 < m)]
  exact (b.live_eval (fun x => f (x.ratio m r) (x.ratio m (-r)))).symm

/-- Explicit obstruction at the actual real budget. No drift or gap assumptions
are required as inputs. The two gaps exhibited by the proof are r/2 and η/2. -/
theorem hard_instance (p : Rule) (y : Report) (B : ℝ) (hB : 256 ≤ B) :
    let m := ⌊B⌋₊
    let r := 4 / Real.sqrt m
    ∃ η δ : ℝ, 0 < η ∧ η < r ∧ r < 1 ∧ (δ = 0 ∨ δ = 1/10) ∧
      (if 4096 ≤ B then (0.5033:ℝ) else 0.5031) * modulus B δ r η <
      max (Real.sqrt (loss p m y δ r η 1)) (Real.sqrt (loss p m y δ (-r) (-η) 0)) := by
  intro m r
  have hm : 256 ≤ m := Nat.le_floor (by norm_num; assumption)
  have hmr : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hrm : (m:ℝ)*r^2 = 16 := by
    unfold r
    rw [div_pow, Real.sq_sqrt hpos.le]
    field_simp
    norm_num
  have hu : r < 1 := by
    have hsq : r^2 < 1 := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      linarith
    nlinarith
  have hlo : (m:ℝ) ≤ B := Nat.floor_le (by linarith)
  have h := obstruction p y hm hlo hr hrm
  have ep : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η,⟨he,δ,hd,hδ⟩,hp⟩ := (h.and ep).exists
  have hc : 4096 ≤ m ↔ 4096 ≤ B := by
    rw [show m = ⌊B⌋₊ from rfl, Nat.le_floor_iff (by linarith : 0 ≤ B)]
    norm_num
  refine ⟨η,δ,hp,he,hu,hd,?_⟩
  simpa only [floorBound, hc] using hδ

end ThresholdHC.Universal.CapRule
end
