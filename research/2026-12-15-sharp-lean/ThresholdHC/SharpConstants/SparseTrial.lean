import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import ThresholdHC.SharpConstants.Sparse

/-!
# The inventory inequality for rare deterministic coins

The first three odd terms of the inverse hyperbolic tangent suffice.
We evaluate this polynomial at the hyperbolic tangent and verify its
bound directly by differentiation.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Real

private theorem inventory_deriv (v : ℝ) : HasDerivAt tanh (1 - tanh v ^ 2) v := by
  have hc := cosh_pos v
  rw [tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) hc.ne' using 1
  · funext x
    exact tanh_eq_sinh_div_cosh x
  · field_simp

private theorem inventory_nonneg {v : ℝ} (hv : 0 ≤ v) : 3 * tanh v ^ 2 / 2 ≤ v := by
  let f (z : ℝ) := z - (tanh z + tanh z ^ 3 / 3 + tanh z ^ 5 / 5)
  have hd (z : ℝ) : HasDerivAt f (tanh z ^ 6) z := by
    have d := inventory_deriv z
    convert! (hasDerivAt_id' z).sub ((d.add ((d.pow 3).div_const 3)).add
        ((d.pow 5).div_const 5)) using 1
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg (f' := fun t => tanh t ^ 6)
    hd (fun t => show 0 ≤ tanh t ^ 6 by positivity)
  have hh := hm hv
  have hz : f 0 = 0 := by simp [f]
  rw [hz] at hh
  have hp (x : ℝ) : 0 ≤ 1 - 3/2*x + x^2/3 + x^4/5 := by
    linarith only [sq_nonneg (x^2-1), sq_nonneg (x-1), sq_nonneg (20*x-21)]
  have ht : 0 ≤ tanh v := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hv) (cosh_pos _).le
  unfold f at hh
  linarith only [hh, mul_nonneg ht (hp (tanh v))]

theorem sparseExpected_inventory (v : ℝ) : 3 * tanh v ^ 2 / 2 ≤ |v| := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    exact inventory_nonneg hv
  · rw [abs_of_nonpos hv]
    simpa only [Real.tanh_neg, neg_sq] using inventory_nonneg (neg_nonneg.mpr hv)

theorem sparseExpected_odds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    tanh ((log a - log b)/2) = (a-b)/(a+b) := by
  let v := (log a - log b)/2
  have hs : exp v * exp v = a/b := by
    rw [← exp_add, show v + v = log a - log b by unfold v; ring,
      exp_sub, exp_log ha, exp_log hb]
  have hi : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  change tanh v = _
  rw [tanh_eq, ← mul_div_mul_right _ _ (exp_pos v).ne', sub_mul, add_mul, hs, hi]
  field_simp

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins with an expected work constraint

A node records unnormalized expected future work and squared loss, both
weighted by the likelihood of its prefix. A new label is always available
by choosing an index past the end of the list. The stopping action and
both children of a flip may be different at every ordered history.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory

inductive Trial (e : ℝ) : Tape → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → Prop
  | stop (T : Tape) (z : ℝ) : Trial e T (fun _ _ => 0)
      (fun a b => likelihood e a b T * (z-target e a b)^2)
  | flip (i : ℕ) {T : Tape} {c d f g : ℝ → ℝ → ℝ} :
      Trial e (read T i true) c f → Trial e (read T i false) d g →
      Trial e T (fun a b => likelihood e a b T + (c a b + d a b)/2)
        (fun a b => (f a b + g a b)/2)
  | mix {T : Tape} {c d f g : ℝ → ℝ → ℝ} (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) :
      Trial e T c f → Trial e T d g →
      Trial e T (fun a b => p*c a b+(1-p)*d a b) (fun a b => p*f a b+(1-p)*g a b)
  | random {T : Tape} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (c f : Ω → ℝ → ℝ → ℝ) (h : ∀ ω, Trial e T (c ω) (f ω))
      (hc : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, Integrable (fun ω => c ω a b) μ)
      (hf : ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1, Integrable (fun ω => f ω a b) μ) :
      Trial e T (fun a b => ∫ ω, c ω a b ∂μ) (fun a b => ∫ ω, f ω a b ∂μ)

def expectedImprovements (B e : ℝ) : Set ℝ :=
  {g | ∃ c f, Trial e [] c f ∧ ∀ a ∈ Icc (-1:ℝ) 1, ∀ b ∈ Icc (-1:ℝ) 1,
    c a b ≤ B ∧ g ≤ 1 - f a b}

def expectedGain (B e : ℝ) := sSup (expectedImprovements B e)

def budgetGain (B : ℝ) := if B ≤ 3 then B/3 else 2-3/B

theorem word_nonneg_of_abs {x : ℝ} (hx : |x| ≤ 1/2) (w : List Bool) : 0 ≤ word x w := by
  induction w with
  | nil => simp [word]
  | cons b w h =>
    obtain ⟨hl,hu⟩ := abs_le.mp hx
    cases b <;> rw [word] <;> exact mul_nonneg (by linarith) h

private theorem positive_lik {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (T : Tape) :
    0 ≤ likelihood e 1 1 T := by
  have he' : e^2 ≤ 1/2 := by nlinarith [he.1,he.2]
  induction T with
  | nil => simp [likelihood]
  | cons w T h =>
    change 0 ≤ factor e 1 1 w * likelihood e 1 1 T
    apply mul_nonneg _ h
    have hc := word_nonneg_of_abs (x := e^2) (by rwa [abs_of_nonneg (sq_nonneg _)]) w
    have hr := word_nonneg_of_abs (x := 1/2) (by norm_num) w
    have h₀ := he.1
    have h₁ : 0 < 1-e := by linarith [he.2]
    simp only [factor, sub_self, zero_mul, add_zero]
    positivity

private theorem positive_trial {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) {T : Tape}
    {c f : ℝ → ℝ → ℝ} (h : Trial e T c f) : 0 ≤ f 1 1 := by
  induction h with
  | stop T z => exact mul_nonneg (positive_lik he T) (sq_nonneg _)
  | flip i _ _ h₁ h₂ => positivity
  | mix p hp _ _ h₁ h₂ =>
      exact add_nonneg (mul_nonneg hp.1 h₁) (mul_nonneg (sub_nonneg.mpr hp.2) h₂)
  | random _ _ _ _ _ _ ih => exact integral_nonneg ih

theorem expectedImprovements_bddAbove (B : ℝ) {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) :
    BddAbove (expectedImprovements B e) := by
  refine ⟨1, ?_⟩
  rintro g ⟨c,f,h,hg⟩
  exact (hg 1 (by norm_num) 1 (by norm_num)).2.trans (sub_le_self _ (positive_trial he h))

end ThresholdHC.SharpConstants.Sparse
end

/-!
# A finite-sample safeValue for rare deterministic coins

The ideal experiment has fair common coins. Its likelihood for a fixed
rare sign is `baseline`. On histories with no rare reveal the likelihood
is `survivor`, since a label's rare alternative is discarded after its
J-th unanimous bit is tested once more. The safeValue uses both masses.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

def sgnBool (b : Bool) : ℝ := if b then 1 else -1

def rareWord (b : Bool) (w : List Bool) := word (sgnBool b / 2) w

def baseline (e : ℝ) (b : Bool) (T : Tape) :=
  (T.map (fun w => 1-e + e*rareWord b w)).prod

def discount (e : ℝ) (T : Tape) :=
  (T.map (fun w => (1-2*e^2)^w.length)).prod

def odds (e : ℝ) := e/(1-e)

def price (J : ℕ) := 3-4/(2:ℝ)^J

def stepRate (e : ℝ) (J : ℕ) (t : ℝ) :=
  ((1-e)*t+e)^2 * (odds e / price J + 10*(odds e*2^J)^2) + 2*e^2

def ticket (J : ℕ) (b : Bool) (w : List Bool) : ℝ :=
  if w.length ≤ J then rareWord b w else 0

def survivor (e : ℝ) (J : ℕ) (b : Bool) (T : Tape) :=
  (T.map (fun w => 1-e + e*ticket J b w)).prod

def reserve (x : ℝ) := max (3*x/2-2) 0

def inventory (e : ℝ) (J : ℕ) (T : Tape) :=
  odds e * (T.map (fun w => reserve (ticket J true w) + reserve (ticket J false w))).sum

def capital (a b : ℝ) := (a+b)/4 + a*b/(a+b)

def safeValue (c i a b : ℝ) := capital a b - (a+b)/2 * i/c

def potentialAt (e : ℝ) (J : ℕ) (T : Tape) :=
  safeValue (price J) (inventory e J T) (survivor e J true T) (survivor e J false T)

def prior (t : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ((1+t)*(f 1 1 + f (-1) (-1)) + (1-t)*(f (-1) 1 + f 1 (-1)))/4

def weight (e : ℝ) (T : Tape) := (baseline e true T + baseline e false T)/2

def lowerRisk (e : ℝ) (J : ℕ) (t : ℝ) (T : Tape) :=
  discount e T * ((1-e)^2*(1-t^2)*weight e T + ((1-e)*t+e)^2*potentialAt e J T)

end ThresholdHC.SharpConstants.Sparse
end

/-! # Live words, the reveal price and the two survival likelihoods -/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

variable {e : ℝ} {J : ℕ}

theorem odds_pos (he : e ∈ Ioo (0:ℝ) (1/2)) : 0 < odds e :=
  div_pos he.1 (by linarith [he.2])

theorem odds_eq (he : e ∈ Ioo (0:ℝ) (1/2)) (x : ℝ) :
    1-e + e*x = (1-e)*(1+odds e*x) := by
  have hh : 0 < 1-e := by linarith [he.2]
  unfold odds
  field_simp

theorem two_pow_lower (hJ : 0 < J) : (2:ℝ) ≤ 2^J := by
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hJ

theorem price_mem (hJ : 0 < J) : price J ∈ Icc (1:ℝ) 3 := by
  have h : 4/(2:ℝ)^J ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith [two_pow_lower hJ])
  exact ⟨by unfold price; linarith, sub_le_self _ (by positivity)⟩

theorem rareWord_cons (b c : Bool) (w : List Bool) :
    rareWord b (c::w) = if b = c then 2*rareWord b w else 0 := by
  cases b <;> cases c <;> norm_num [rareWord,sgnBool,word]

theorem rareWord_cases (b : Bool) (w : List Bool) :
    rareWord b w = 0 ∨ rareWord b w = 2^w.length := by
  induction w with
  | nil => right; simp [rareWord,word]
  | cons c w ih =>
    rw [rareWord_cons]
    split
    · rcases ih with h|h
      · left; simp [h]
      · right; rw [h,List.length_cons,pow_succ,mul_comm]
    · exact Or.inl rfl

theorem rareWord_nonneg (b : Bool) (w : List Bool) : 0 ≤ rareWord b w := by
  rcases rareWord_cases b w with h|h <;> rw [h]; positivity

theorem ticket_nonneg (J : ℕ) (b : Bool) (w : List Bool) : 0 ≤ ticket J b w := by
  unfold ticket
  split
  · exact rareWord_nonneg _ _
  · exact le_rfl

theorem ticket_bound (J : ℕ) (b : Bool) (w : List Bool) : ticket J b w ≤ 2^J := by
  unfold ticket
  split
  next h =>
    rcases rareWord_cases b w with hh|hh
    · rw [hh]; positivity
    · rw [hh]; exact pow_le_pow_right₀ (by norm_num) h
  · positivity

theorem ticket_cases (J : ℕ) (w : List Bool) :
    (ticket J true w = 1 ∧ ticket J false w = 1) ∨
    (ticket J true w = 0 ∧ ticket J false w = 0) ∨
    (2 ≤ ticket J true w ∧ ticket J false w = 0) ∨
    (ticket J true w = 0 ∧ 2 ≤ ticket J false w) := by
  cases w with
  | nil => left; simp [ticket,rareWord,word]
  | cons b w =>
    right
    unfold ticket
    split
    · have h := two_pow_lower (show 0 < (b::w).length by simp)
      cases b
      · have ht : rareWord true (false::w) = 0 := by simp [rareWord_cons]
        rcases rareWord_cases false (false::w) with hh|hh
        · exact Or.inl ⟨ht,hh⟩
        · exact Or.inr (Or.inr ⟨ht,hh ▸ h⟩)
      · have ht : rareWord false (true::w) = 0 := by simp [rareWord_cons]
        rcases rareWord_cases true (true::w) with hh|hh
        · exact Or.inl ⟨hh,ht⟩
        · exact Or.inr (Or.inl ⟨hh ▸ h,ht⟩)
    · exact Or.inl ⟨rfl,rfl⟩

theorem survivor_pos (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (b : Bool) (T : Tape) :
    0 < survivor e J b T := by
  induction T with
  | nil => simp [survivor]
  | cons w T h =>
    change 0 < (1-e + e*ticket J b w) * survivor e J b T
    exact mul_pos (add_pos_of_pos_of_nonneg (by linarith [he.2])
      (mul_nonneg he.1.le (ticket_nonneg J b w))) h

theorem survivor_le (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (b : Bool) (T : Tape) :
    survivor e J b T ≤ baseline e b T := by
  induction T with
  | nil => simp [survivor,baseline]
  | cons w T h =>
    have hw : ticket J b w ≤ rareWord b w := by
      unfold ticket
      split
      · exact le_rfl
      · exact rareWord_nonneg _ _
    change (1-e + e*ticket J b w) * survivor e J b T ≤
      (1-e + e*rareWord b w) * baseline e b T
    exact mul_le_mul (by gcongr; exact he.1.le) h (survivor_pos he J b T).le
      (add_nonneg (by linarith [he.2]) (mul_nonneg he.1.le (rareWord_nonneg b w)))

end ThresholdHC.SharpConstants.Sparse
end

/-! The fair-background likelihood is harmonic. Each actual background
bit costs at most one factor of the discount relative to this reference. -/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

theorem baseline_split (e : ℝ) (b : Bool) (T : Tape) (i : ℕ) :
    (baseline e b (read T i true) + baseline e b (read T i false))/2 = baseline e b T := by
  have he : baseline e b (T[i]?.getD [] :: T.eraseIdx i) = baseline e b T := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map (fun w => 1-e + e*rareWord b w)).prod_eq
    · rw [List.getElem?_eq_none (by omega),Option.getD_none,List.eraseIdx_of_length_le (by omega)]
      simp [baseline,rareWord,word]
  refine Eq.trans ?_ he
  simp only [Sparse.read,baseline,List.map_cons,List.prod_cons,rareWord,word]
  ring

theorem discount_read (e : ℝ) (T : Tape) (i : ℕ) (b : Bool) :
    discount e (read T i b) = (1-2*e^2)*discount e T := by
  have he : discount e (T[i]?.getD [] :: T.eraseIdx i) = discount e T := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h,Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map (fun w => (1-2*e^2)^w.length)).prod_eq
    · rw [List.getElem?_eq_none (by omega),Option.getD_none,List.eraseIdx_of_length_le (by omega)]
      simp [discount]
  conv_rhs => rw [← he]
  simp only [Sparse.read,discount,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
  ring

theorem discount_nonneg {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (T : Tape) : 0 ≤ discount e T := by
  have hp : 0 ≤ 1-2*e^2 := by nlinarith [he.1,he.2]
  induction T with
  | nil => simp [discount]
  | cons w T ih => exact mul_nonneg (pow_nonneg hp _) ih

private theorem rare_nonneg (b : Bool) (w : List Bool) : 0 ≤ rareWord b w := by
  unfold rareWord
  induction w with
  | nil => simp [word]
  | cons a w ih => cases a <;> rw [word] <;> exact mul_nonneg (by cases b <;> norm_num [sgnBool]) ih

private theorem word_lower {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (a : Bool) (w : List Bool) :
    (1-2*e^2)^w.length ≤ word (if a then e^2 else -(e^2)) w := by
  have hp : 0 ≤ 1-2*e^2 := by nlinarith [he.1,he.2]
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    cases b <;> rw [List.length_cons,pow_succ',word]
    all_goals
      apply mul_le_mul _ ih (pow_nonneg hp _)
      all_goals cases a <;> simp <;> nlinarith

theorem fair_dominance {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2)) (a b : Bool) (T : Tape) :
    discount e T * baseline e b T ≤ likelihood e (sgnBool a) (sgnBool b) T := by
  have he₀ := he.1.le
  have he₁ : 0 ≤ 1-e := by linarith [he.2]
  have hp : 0 ≤ 1-2*e^2 := by nlinarith [he.1,he.2]
  have hbase (U : Tape) : 0 ≤ baseline e b U := by
    induction U with
    | nil => simp [baseline]
    | cons w U ih => exact mul_nonneg (add_nonneg he₁ (mul_nonneg he₀ (rare_nonneg b w))) ih
  induction T with
  | nil => simp [baseline,discount,likelihood]
  | cons w T ih =>
    have h : (1-2*e^2)^w.length * (1-e+e*rareWord b w) ≤ factor e (sgnBool a) (sgnBool b) w := by
      have hh := mul_le_mul_of_nonneg_left (word_lower he a w) he₁
      have hi := mul_le_of_le_one_left (mul_nonneg he₀ (rare_nonneg b w))
        (pow_le_one₀ hp (show 1-2*e^2 ≤ 1 by nlinarith) (n := w.length))
      have heq : factor e (sgnBool a) (sgnBool b) w =
          (1-e)*word (if a then e^2 else -(e^2)) w+e*rareWord b w := by
        cases a <;> cases b <;> simp [factor,rareWord,sgnBool] <;> ring
      rw [heq]
      linarith only [hh,hi]
    have hn := mul_nonneg (pow_nonneg hp w.length) (add_nonneg he₁ (mul_nonneg he₀ (rare_nonneg b w)))
    change ((1-2*e^2)^w.length * discount e T) *
      ((1-e+e*rareWord b w) * baseline e b T) ≤
      factor e (sgnBool a) (sgnBool b) w * likelihood e (sgnBool a) (sgnBool b) T
    rw [mul_mul_mul_comm]
    exact mul_le_mul h ih (mul_nonneg (discount_nonneg he T) (hbase T)) (hn.trans h)

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Terminal comparison for the sparse expected-work potential

The reserve held for each word bounds half of its absolute log odds.
The inventory thus covers the discrepancy between the terminal harmonic
mean of the survivor likelihoods and the capital.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Real

variable {e : ℝ} {J : ℕ}

private theorem log_reserve (he : e ∈ Ioo (0:ℝ) (1/2)) {x : ℝ} (hx : 2 ≤ x) :
    |log (1-e + e*x) - log (1-e + e*0)| ≤ 2*odds e * (reserve x + reserve 0) := by
  have ht := odds_pos he
  have hh : 0 < 1-e := by linarith [he.2]
  have hu : 1 ≤ 1 + odds e*x := le_add_of_nonneg_right
    (mul_nonneg ht.le (by linarith))
  have hr : x ≤ 2 * (reserve x + reserve 0) := by
    unfold reserve
    linarith only [hx, le_max_left (3*x/2 - 2) 0, le_max_right (3*(0:ℝ)/2 - 2) 0]
  have hp := lt_of_lt_of_le zero_lt_one hu
  rw [mul_zero, add_zero, odds_eq he, log_mul hh.ne' hp.ne', add_sub_cancel_left,
    abs_of_nonneg (log_nonneg hu)]
  linarith only [log_le_sub_one_of_pos hp, mul_le_mul_of_nonneg_left hr ht.le]

private theorem ticket_reserve (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (w : List Bool) :
    |log (1-e + e*ticket J true w) - log (1-e + e*ticket J false w)| ≤
      2*odds e * (reserve (ticket J true w) + reserve (ticket J false w)) := by
  rcases ticket_cases J w with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,h'⟩
  · norm_num [h,h', reserve]
  · norm_num [h,h', reserve]
  · rw [h']
    exact log_reserve he h
  · rw [h, abs_sub_comm, add_comm (reserve 0)]
    exact log_reserve he h'

theorem inventory_log_odds (he : e ∈ Ioo (0:ℝ) (1/2)) (J : ℕ) (T : Tape) :
    |log (survivor e J true T) - log (survivor e J false T)| ≤ 2 * inventory e J T := by
  induction T with
  | nil => simp [survivor, inventory]
  | cons w T ih =>
    have hp (b : Bool) : 0 < 1-e + e*ticket J b w :=
      add_pos_of_pos_of_nonneg (by linarith [he.2])
        (mul_nonneg he.1.le (ticket_nonneg J b w))
    have hr : inventory e J (w::T) = odds e *
        (reserve (ticket J true w) + reserve (ticket J false w)) + inventory e J T := by
      simp only [inventory, List.map_cons, List.sum_cons, mul_add]
    change |log ((1-e + e*ticket J true w) * survivor e J true T) -
      log ((1-e + e*ticket J false w) * survivor e J false T)| ≤ _
    rw [hr, log_mul (hp true).ne' (survivor_pos he J true T).ne',
      log_mul (hp false).ne' (survivor_pos he J false T).ne', add_sub_add_comm]
    apply (abs_add_le _ _).trans
    linarith only [ticket_reserve he J w, ih]

theorem potentialAt_terminal (he : e ∈ Ioo (0:ℝ) (1/2)) (hJ : 0 < J) (T : Tape) :
    let a := survivor e J true T
    let b := survivor e J false T
    potentialAt e J T ≤ 2*a*b/(a+b) := by
  intro a b
  have ha : 0 < a := survivor_pos he J true T
  have hb : 0 < b := survivor_pos he J false T
  have hp : 0 < price J := lt_of_lt_of_le zero_lt_one (price_mem hJ).1
  have h := sparseExpected_inventory ((log a - log b)/2)
  rw [sparseExpected_odds ha hb, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hu : |log a - log b| ≤ 2 * inventory e J T := inventory_log_odds he J T
  have hd : ((a-b)/(a+b))^2 / 2 ≤ inventory e J T / price J := by
    apply (le_div_iff₀ hp).mpr
    linarith only [h, hu, mul_le_mul_of_nonneg_right (price_mem hJ).2
      (sq_nonneg ((a-b)/(a+b)))]
  change capital a b - (a+b)/2 * inventory e J T / price J ≤ _
  rw [mul_div_assoc]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (a+b)/2 by positivity)) _).trans ?_
  apply le_of_eq
  unfold capital
  field_simp
  ring

end ThresholdHC.SharpConstants.Sparse
end
