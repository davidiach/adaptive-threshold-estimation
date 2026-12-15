import ThresholdHC.Universal.CapRule

/-!
# The two-gap experiments are probability laws

For each completed or incomplete coin, multiply its mixed likelihood
into the fair weight exactly once. The result is a probability law for
every controller, every mixture weight in [0,1] and both drift signs.
-/
noncomputable section
namespace ThresholdHC.Universal.CapRule
open Finset Likelihood CapFlow

def pair (δ r η : ℝ) (n k : ℕ) :=
  (1-δ)*word η n k + δ*word r n k

theorem pair_zero (δ r η : ℝ) : pair δ r η 0 0 = 1 := by simp [pair, word]

theorem pair_split (δ r η : ℝ) (n k : ℕ) (hk : k ≤ n) :
    (pair δ r η (n+1) (k+1) + pair δ r η (n+1) k)/2 = pair δ r η n k := by
  unfold pair word
  rw [Nat.add_sub_add_right, show n+1-k=n-k+1 by omega]
  simp only [pow_succ]
  ring

def liveMass (δ r η : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), mass n k * pair δ r η n k

theorem live_zero (δ r η : ℝ) : liveMass δ r η 0 = 1 := by
  simp [liveMass, mass, pair_zero]

theorem incoming_pair (δ r η : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+2), incoming n k * pair δ r η (n+1) k = liveMass δ r η n := by
  rw [incoming_expectation]
  apply sum_congr rfl
  intro k hk
  rw [pair_split _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem put_pair (N K : ℕ → ℕ) (t n k : ℕ) (δ r η : ℝ) :
    density (t+1) (put N t n) (put K t k) δ r η =
      density t N K δ r η * pair δ r η n k := by
  unfold density pair
  rw [prod_range_succ]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [put, (mem_range.mp hi).ne]
  · simp [put]

def active (δ r η : ℝ) (t : ℕ) (x : History) :=
  density t x.N x.K δ r η * liveMass δ r η x.age

theorem active_branch (p : Rule) (δ r η : ℝ) (t : ℕ) (x : History) :
    (p.branch t x).eval (active δ r η (t+1)) = active δ r η t x := by
  rw [Rule.branch, Rows.plus_eval, Rows.single_eval, Rows.bind_eval]
  have hl (k : ℕ) : (Rows.lottery (p.choose t x k) (x.restart t k)).eval (active δ r η (t+1)) =
      density t x.N x.K δ r η * pair δ r η (x.age+1) k := by
    simp only [Rows.lottery, Rows.eval, active, History.restart, put_pair, live_zero, mul_one]
    rw [← sum_mul, Lottery.total, one_mul]
  simp only [hl]
  simp only [Rows.eval, stoppedRows, id_eq, active, History.advance,
    put_pair, pair_zero, mul_one]
  rw [← incoming_pair δ r η x.age, liveMass, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [← mass_step x.age k (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold stopped
  split <;> ring

theorem active_total (p : Rule) (δ r η : ℝ) (t : ℕ) :
    (p.population t).eval (active δ r η t) = 1 := by
  induction t with
  | zero =>
    simp only [Rule.population, Rows.lottery, Rows.eval, active, History.fresh, live_zero,
      density, range_zero, prod_empty, mul_one, p.first.total]
  | succ t ih =>
    rw [Rule.population, Rows.bind_eval]
    simp only [active_branch, ih]

theorem last_pair (t : ℕ) (δ r η : ℝ) (x : History) :
    (lastRows x).eval (fun y => density (t+1) (y.N (t+1)) (y.K (t+1)) δ r η) =
      active δ r η t x := by
  simp only [Rows.eval, lastRows, EndRow.N, EndRow.K, Nat.add_sub_cancel,
    put_pair, active]
  rw [← incoming_pair, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

/-- These are probabilities of the observable terminal rows. -/
def probability (p : Rule) (m : ℕ) (δ r η : ℝ) (i : (p.table m).ι) :=
  let b := p.table m
  b.w i * density m ((b.val i).N m) ((b.val i).K m) δ r η

theorem probability_nonneg (p : Rule) (m : ℕ) {δ r η : ℝ}
    (hd : δ ∈ Set.Icc (0:ℝ) 1) (hr : r^2 < 1) (he : η^2 < 1)
    (i) (hi : i ∈ (p.table m).live) : 0 ≤ probability p m δ r η i := by
  refine mul_nonneg ((p.table m).positive i hi).le ?_
  exact prod_nonneg fun _ _ => add_nonneg
    (mul_nonneg (sub_nonneg.mpr hd.2) (word_nonneg he _ _))
    (mul_nonneg hd.1 (word_nonneg hr _ _))

theorem probability_total (p : Rule) (m : ℕ) (hm : 0 < m) (δ r η : ℝ) :
    ∑ i ∈ (p.table m).live, probability p m δ r η i = 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let F : EndRow → ℝ := fun y => density (t+1) (y.N (t+1)) (y.K (t+1)) δ r η
  rw [show (∑ i ∈ (p.table (t+1)).live, probability p (t+1) δ r η i) =
    (p.table (t+1)).eval F from (p.table (t+1)).live_eval F]
  rw [Rule.table, Nat.add_sub_cancel, Rows.bind_eval]
  simp only [F, last_pair, active_total]

end ThresholdHC.Universal.CapRule
end
