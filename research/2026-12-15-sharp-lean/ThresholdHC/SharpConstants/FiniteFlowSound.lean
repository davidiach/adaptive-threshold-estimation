import ThresholdHC.SharpConstants.FiniteFlowSpec
import ThresholdHC.SharpConstants.FiniteFlowWeights

/-!
# Error propagation for a rounded score table

An entry rounded down at each update loses at most one unit per step.
The only measurements at time zero are exact. No approximation to a
mass or to the position of the moving boundary is used.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.FlowCheck

variable {w : ℕ → ℕ}

theorem Sound.row (h : Sound w) {n : ℕ} (hn : n < 1024) :
    edge w n ≤ n ∧ edge w n % 2 = n % 2 ∧
    0 < left n (edge w n) ∧ 0 < debt n (edge w n) ∧
    (n%2 = 0 → z w n 0 = (n+1)*center (n/2)*scale / 2^n) ∧
    (n < 1023 → checkAll (mix n (w n) (w (n+1))) (edge w n/2) = true) := by
  have H := h n hn
  simp only [test, Bool.and_eq_true] at H
  have r := H.1.1
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := r
  refine ⟨a,b,c,d,fun hp => ?_,fun hm => ?_⟩
  · rw [ite_eq_left hp, decide_eq_true_eq] at e
    exact e
  · rw [ite_eq_left hm] at f
    exact f

theorem Sound.straddle (h : Sound w) {n : ℕ} (hn : n < 1024) :
    0 < heatRaw n (edge w n) ∧ heatRaw n (edge w n+2) < 0 := by
  obtain ⟨a,_,b,c,_⟩ := h.row hn
  have d := den_pos n (edge w n)
  have hl : 0 < heatMass n (edge w n) := by rw [weight_left _ _ a]; positivity
  have hr : 0 < max 0 (-heatRaw n (edge w n+2)) := by rw [weight_debt _ _ a]; positivity
  simpa only [heatMass, lt_max_iff, lt_self_iff_false, false_or, neg_pos] using And.intro hl hr

theorem positive_inside {n i j : ℕ} (hj : j ≤ n) (hp : j%2 = i%2)
    (hi : heatRaw n (i+2) < 0) (hm : 0 < heatRaw n j) : j ≤ i := by
  by_contra! hji
  have hh : ∀ k : ℕ, i+2+2*k ≤ n → heatRaw n (i+2+2*k) < 0 := by
    intro k
    induction k with
    | zero => intro _; simpa using hi
    | succ k ih =>
      intro hk
      rw [show i+2+2*(k+1) = i+2+2*k+2 by omega]
      exact heatRaw_outward n _ (by omega) (ih (by omega)).le
  have he : i+2+2*((j-i-2)/2) = j := by omega
  have hb := hh ((j-i-2)/2) (by omega)
  rw [he] at hb
  exact lt_asymm hm hb

theorem Sound.inside (h : Sound w) {n j : ℕ} (hn : n < 1024) (hj : j ≤ n)
    (hp : j%2 = n%2) (hm : 0 < heatMass n j) : j ≤ edge w n := by
  simp only [heatMass, lt_max_iff, lt_self_iff_false, false_or] at hm
  exact positive_inside hj (hp.trans (h.row hn).2.1.symm) (h.straddle hn).2 hm

theorem Sound.exit (h : Sound w) {n j : ℕ} (hn : n < 1024) (hj : j ≤ n)
    (hp : j%2 = n%2) (hx : heatMass (n+1) (j+1) < heatArrival n (j+1)) :
    j = edge w n := by
  obtain ⟨a,b⟩ := heatExit_parents n j hj hx
  obtain ⟨c,d⟩ := h.straddle hn
  have he := hp.trans (h.row hn).2.1.symm
  exact le_antisymm (positive_inside hj he d a) (positive_inside (h.row hn).1 he.symm b c)

theorem round_bounds {a b k : ℕ} (hb : 0 < b) (he : k = a/b) :
    (k:ℝ)*b ≤ a ∧ (a:ℝ) ≤ ((k:ℝ)+1)*b := by
  subst k
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · have H := Nat.div_add_mod a b
    have h := Nat.mod_lt a hb
    rw [Nat.mul_comm] at H
    have : a ≤ (a/b+1)*b := by rw [Nat.add_mul, one_mul]; omega
    exact_mod_cast this

theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

theorem Sound.tie (h : Sound w) {n : ℕ} (hn : n < 1024) (hp : n % 2 = 0) :
    ↑(z w n 0) ≤ (scale:ℝ)*heatScore n 0 ∧
    (scale:ℝ)*heatScore n 0 ≤ ↑(z w n 0) + n := by
  have e := (h.row hn).2.2.2.2.1 hp
  rw [center_eq, Nat.centralBinom_eq_two_mul_choose, show 2*(n/2)=n by omega] at e
  rw [heatScore_tie, heatReset, ite_eq_left hp]
  by_cases hn0 : n = 0
  · subst n
    simp at e
    simp [e]
  have ⟨hl,hu⟩ := round_bounds (by positivity) e
  push_cast at hl hu
  have hp2 : (0:ℝ) < 2^n := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hp2, div_le_iff₀ hp2]
  have H : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  constructor
  · linarith only [hl]
  · linarith only [hu, mul_nonneg (sub_nonneg.mpr H) hp2.le]

theorem weighted_average {A B Z U V R T N S : ℝ} (hd : 0 < A+B)
    (hlo : Z*(A+B) ≤ A*U+B*V) (hhi : A*U+B*V ≤ (Z+1)*(A+B))
    (ha : A*U ≤ A*(S*R) ∧ A*(S*R) ≤ A*(U+N))
    (hb : B*V ≤ B*(S*T) ∧ B*(S*T) ≤ B*(V+N)) :
    Z ≤ S*((A*R+B*T)/(A+B)) ∧ S*((A*R+B*T)/(A+B)) ≤ Z+(N+1) := by
  rw [← mul_div_assoc, le_div_iff₀ hd, div_le_iff₀ hd]
  exact ⟨by linarith only [ha.1,hb.1,hlo], by linarith only [ha.2,hb.2,hhi]⟩

theorem Sound.score (h : Sound w) {n j : ℕ} (hn : n < 1024) (hj : j ≤ n)
    (hp : j%2 = n%2) (hm : 0 < heatMass n j) :
    ↑(z w n j) ≤ (scale:ℝ)*heatScore n j ∧
    (scale:ℝ)*heatScore n j ≤ ↑(z w n j) + n := by
  induction n generalizing j with
  | zero =>
    rw [show j=0 by omega]
    exact h.tie hn rfl
  | succ n ih =>
    cases j with
    | zero => exact h.tie hn hp.symm
    | succ s =>
      have hs : s ≤ n := by omega
      have hp' : s%2 = n%2 := by omega
      have hN : n < 1024 := by omega
      have hl : 0 < heatMass n s := by
        by_contra! h0
        have h1 : heatRaw n s ≤ 0 := (le_max_right _ _).trans h0
        have h2 := heatRaw_outward n s (by omega) h1
        rw [heatMass, heatRaw_parents, max_eq_left (by linarith)] at hm
        exact lt_irrefl _ hm
      have he := h.inside hN hs hp' hl
      have heq := checkAll_spec ((h.row hN).2.2.2.2.2 (by omega)) (s/2) (by omega)
      simp only [mix, decide_eq_true_eq, show 2*(s/2)+n%2=s by omega] at heq
      have hden := den_pos n s
      have hd : (0:ℝ) < den n s := by exact_mod_cast hden
      have ha := ih hN hs hp' hl
      rw [weight_left _ _ hs] at hl
      have hl' : 0 < left n s := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hl)
      have hd' : 0 < left n s + right n s := by omega
      have ⟨lo,hi⟩ := round_bounds hd' heq
      push_cast at lo hi
      have hb :
          ↑(right n s) * (z w n (s+2):ℝ) ≤ ↑(right n s) * (↑scale * heatScore n (s+2)) ∧
          ↑(right n s) * (↑scale * heatScore n (s+2)) ≤ ↑(right n s) * (↑(z w n (s+2)) + (n:ℝ)) := by
        by_cases hr : right n s = 0
        · simp [hr]
        have hrp : 0 < heatMass n (s+2) := by
          rw [weight_right _ _ hs]
          exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero hr) hd
        have hle : s+2 ≤ n := by
          by_contra! hlt
          rw [show s=n by omega, heatMass_edge] at hrp
          exact lt_irrefl _ hrp
        have hb := ih hN hle (by omega) hrp
        exact ⟨mul_le_mul_of_nonneg_left hb.1 (by positivity),
          mul_le_mul_of_nonneg_left hb.2 (by positivity)⟩
      rw [heatScore, weight_left _ _ hs, weight_right _ _ hs, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, ← add_div, div_div_div_cancel_right₀ hd.ne']
      push_cast
      exact weighted_average (by exact_mod_cast hd') lo hi
        ⟨mul_le_mul_of_nonneg_left ha.1 (by positivity),
          mul_le_mul_of_nonneg_left ha.2 (by positivity)⟩ hb

end ThresholdHC.SharpConstants.FlowCheck
