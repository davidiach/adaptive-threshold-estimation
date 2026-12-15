import ThresholdHC.SharpConstants.Sparse

/-!
# Rare deterministic coins. Uniform bounds on a growing tape

A direct pathwise bound suffices for the short-cap expansion. Charge a word of
length n the amount 2^n − 1. Concatenating two tapes with charges x and y has
charge x + y + xy, which pays for the product of their likelihood errors.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

def flips (T : Tape) : ℕ := (T.map List.length).sum

theorem flips_read (T : Tape) (i : ℕ) (b : Bool) : flips (read T i b) = flips T + 1 := by
  have he : flips (T[i]?.getD [] :: T.eraseIdx i) = flips T := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h, Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map List.length).sum_eq
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.eraseIdx_of_length_le (by omega)]
      simp [flips]
  simp only [flips, read, List.map_cons, List.sum_cons, List.length_cons] at he ⊢
  omega

private theorem word_step (d u x : ℝ) (hd : 2*|d| ≤ 1) (hx : |x - 1| ≤ 2*|d| *u) :
    |(1+2*d)*x - 1| ≤ 2*|d| *(2*(u+1)-1) := by
  have hd' : |1+2*d| ≤ 2 := by
    apply (abs_add_le ..).trans
    rw [abs_mul]
    norm_num
    linarith
  rw [show (1+2*d)*x - 1 = (1+2*d)*(x-1) + 2*d by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [mul_le_mul hd' hx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]

theorem word_deviation (w : List Bool) {d : ℝ} (hd : 2*|d| ≤ 1) :
    |word d w - 1| ≤ 2*|d| *(2^w.length - 1) := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    rw [List.length_cons, pow_succ', ← sub_add_cancel ((2:ℝ)^w.length) 1]
    cases b with
    | true => rw [word]; exact word_step _ _ _ hd ih
    | false =>
      rw [word]
      have h := word_step (-d) ((2:ℝ)^w.length - 1) (word d w)
      simpa only [abs_neg, mul_neg, ← sub_eq_add_neg] using
        h (by rwa [abs_neg]) (by rwa [abs_neg])

private theorem mix_bound {a x y r : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hx : |x-1| ≤ r)
    (hy : |y-1| ≤ r) : |((1+a)*x + (1-a)*y)/2 - 1| ≤ r := by
  apply abs_le.mpr
  have hp := sub_nonneg.mpr ha.2
  have hn : 0 ≤ 1+a := by linarith [ha.1]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hn,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).1 hp]
  · linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hn,
      mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hp]

theorem factor_deviation (w : List Bool) {e a b : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    |factor e a b w - 1| ≤ 2*e*(2^w.length - 1) ∧
    |factor e a b w - 1 - e*(offset w + b*diff w/2)| ≤ 2*e^2*(2^w.length - 1) := by
  have he₀ := he.1
  have he₁ := he.2
  have he₂ : 2*e^2 ≤ e := by nlinarith
  have hp : 2*|e^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg e)]; linarith
  have hc := mix_bound ha (word_deviation w hp)
    (show |word (-(e^2)) w - 1| ≤ 2*|e^2| *(2^w.length - 1) by
      simpa only [abs_neg] using word_deviation w (d := -(e^2)) (by rwa [abs_neg]))
  rw [abs_of_nonneg (sq_nonneg e)] at hc
  have hr := mix_bound hb
    (show |word (1/2) w - 1| ≤ 2^w.length - 1 by
      have hh := word_deviation w (d := 1/2) (by norm_num)
      norm_num at hh
      exact hh )
    (show |word (-1/2) w - 1| ≤ 2^w.length - 1 by
      have hh := word_deviation w (d := -1/2) (by norm_num)
      norm_num at hh
      rw [neg_div]; exact hh)
  have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 1-e by linarith)
  have hu : 0 ≤ (2:ℝ)^w.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs : |factor e a b w - 1 - e*(offset w + b*diff w/2)| ≤ 2*e^2*(2^w.length - 1) := by
    rw [show factor e a b w - 1 - e*(offset w + b*diff w/2) =
      (1-e)*(((1+a)*word (e^2) w + (1-a)*word (-(e^2)) w)/2 - 1) by
        unfold factor offset diff; ring, abs_mul, abs_of_nonneg (show 0 ≤ 1-e by linarith)]
    exact hc'.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨?_, hs⟩
  have hq : |offset w + b*diff w/2| ≤ 2^w.length - 1 := by
    rw [show offset w + b*diff w/2 =
      ((1+b)*word (1/2) w + (1-b)*word (-1/2) w)/2 - 1 by unfold offset diff; ring]
    exact hr
  apply (abs_sub_le (factor e a b w) (1 + e*(offset w + b*diff w/2)) 1).trans
  rw [← sub_sub, add_sub_cancel_left, abs_mul, abs_of_nonneg he₀]
  linarith only [hs, mul_le_mul_of_nonneg_left hq he₀, mul_le_mul_of_nonneg_right he₂ hu]



private theorem deviation_step {x y u v s t e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : |x - 1| ≤ 2*e*u) (hy : |y - 1| ≤ 2*e*v)
    (hs : |x - 1 - e*s| ≤ 2*e^2*u) (ht : |y - 1 - e*t| ≤ 4*e^2*v) :
    |x*y - 1| ≤ 2*e*((u+1)*(v+1)-1) ∧
    |x*y - 1 - e*(s+t)| ≤ 4*e^2*((u+1)*(v+1)-1) := by
  have he₀ := he.1
  have hc : |(x-1)*(y-1)| ≤ 2*e*u*(2*e*v) := by
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
  have hl (a b c : ℝ) : |a+b+c| ≤ |a| + |b| + |c| :=
    (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
  constructor
  · rw [show x*y - 1 = (x-1) + (y-1) + (x-1)*(y-1) by ring]
    apply (hl ..).trans
    linarith only [hx, hy, hc, mul_le_mul_of_nonneg_right he.2
      (show 0 ≤ e*u*v by positivity)]
  · rw [show x*y - 1 - e*(s+t) = (x-1-e*s) + (y-1-e*t) + (x-1)*(y-1) by ring]
    apply (hl ..).trans
    linarith only [hs, ht, hc, show 0 ≤ e^2*u by positivity]

/-- Deterministic bound uniform over all words, signs, adaptive choices and caps. -/
theorem tape_deviation (T : Tape) {e a b : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) :
    |likelihood e a b T - 1| ≤ 2*e*(2^flips T - 1) ∧
    |likelihood e a b T - 1 - e*(H T + b*D T/2)| ≤ 4*e^2*(2^flips T - 1) := by
  induction T with
  | nil => simp [flips,likelihood,H,D]
  | cons w T ih =>
    obtain ⟨hx,hs⟩ := factor_deviation w he ha hb
    have hu : 0 ≤ (2:ℝ)^w.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hv : 0 ≤ (2:ℝ)^flips T - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have h := deviation_step he hu hv hx ih.1 hs ih.2
    rw [sub_add_cancel, sub_add_cancel] at h
    rw [show flips (w::T) = w.length + flips T by simp [flips], pow_add,
      show H (w::T) + b*D (w::T)/2 = (offset w + b*diff w/2) + (H T + b*D T/2) by
        simp only [H, D, List.map_cons, List.sum_cons]; ring]
    exact h

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Uniform two-sided risk bounds

Write d = e 2^m. A pathwise comparison with the quadratic payoff loses
only O(d) in its leading coefficient, uniformly even over real payments.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set

private theorem density_pair {e a b : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    {m : ℕ} (T : Tape) (hT : flips T = m) :
    |(likelihood e a b T + likelihood e (-a) (-b) T)/2 - 1| ≤ 2*(e*2^m) ∧
    |likelihood e a b T - likelihood e (-a) (-b) T - e*b*D T| ≤ 8*e*(e*2^m) := by
  obtain ⟨hp,hq⟩ := tape_deviation T he ha hb
  obtain ⟨hr,hs⟩ := tape_deviation T he
    (show -a ∈ Icc (-1:ℝ) 1 by constructor <;> linarith [ha.1, ha.2])
    (show -b ∈ Icc (-1:ℝ) 1 by constructor <;> linarith [hb.1, hb.2])
  rw [hT] at hp hq hr hs
  constructor
  · rw [abs_le]
    constructor <;> linarith only [he.1, (abs_le.mp hp).1, (abs_le.mp hp).2,
      (abs_le.mp hr).1, (abs_le.mp hr).2]
  · rw [abs_le]
    constructor <;> linarith only [sq_nonneg e, (abs_le.mp hq).1, (abs_le.mp hq).2,
      (abs_le.mp hs).1, (abs_le.mp hs).2]


private theorem prior_square {x y e D d : ℝ} (hd : d ∈ Icc (0:ℝ) (1/6))
    (h₁ : |(x+y)/2 - 1| ≤ 2*d) (h₂ : |x - y - e*D| ≤ 8*e*d) (z : ℝ) :
    (x+y)/2 - (x*(z-1)^2 + y*(z-(-1))^2)/2 ≤
      e^2*((1/4 + 2*d)*D^2 + 16*d) := by
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 (sq_nonneg z)
  have hb : (x-y-e*D)*z ≤ 8*e*d*|z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
  have hc := mul_nonneg hd.1 (sq_nonneg (|z| - 4*e))
  rw [sub_sq, sq_abs] at hc
  have ht := mul_nonneg (show 0 ≤ 1 - 6*d by linarith [hd.2]) (sq_nonneg (z - e*D/2))
  linarith only [ha,hb,hc,ht,mul_nonneg hd.1 (sq_nonneg (z-e*D)),
    mul_nonneg hd.1 (sq_nonneg (e*D))]

private theorem paired_square {x y e b D d t : ℝ} (he : 0 ≤ e) (hd : 0 ≤ d)
    (ht : |t| ≤ 1) (h₁ : |(x+y)/2 - 1| ≤ 2*d) (h₂ : |x - y - e*b*D| ≤ 8*e*d) :
    e^2*((t*b/2 - 1/4 - 3*d)*D^2 - 2*d) ≤
      (x*(2*t*(e*D/2)-(e*D/2)^2) + y*(2*(-t)*(e*D/2)-(e*D/2)^2))/2 := by
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp h₁).2 (sq_nonneg (e*D))
  have hb : |(x-y-e*b*D)*t*(e*D)| ≤ 8*e*d*1*(e*|D|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h₂ ht (abs_nonneg _) (by positivity))
      (by positivity)
  have hc := mul_nonneg (show 0 ≤ e^2*d by positivity) (sq_nonneg (|D|-1))
  rw [sub_sq, sq_abs] at hc
  linarith only [ha,(abs_le.mp hb).1,hc,mul_nonneg hd (sq_nonneg (e*D))]

theorem target_abs {e a b : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) : |target e a b| ≤ 1 := by
  have h : 0 ≤ 1 - e := by linarith [he.2]
  unfold target
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg h, abs_of_nonneg he.1]
  linarith only [mul_le_of_le_one_right h (abs_le.mpr ha),
    mul_le_of_le_one_right he.1 (abs_le.mpr hb)]

/-- Bayes lower bound on squared risk under the two all-equal sign laws. -/
theorem prior_tree (m r : ℕ) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (hd : e*2^m ≤ 1/6) (p : Policy m r) (z : Pay r) (T : Tape) (hT : flips T + r = m) :
    (likelihood e 1 1 T + likelihood e (-1) (-1) T)/2 -
      (risk e 1 1 m r p z T + risk e (-1) (-1) m r p z T)/2 ≤
    e^2*((1/4 + 2*(e*2^m))*fair m (fun U => D U ^ 2) r p T + 16*(e*2^m)) := by
  induction r generalizing T with
  | zero =>
    have h₀ := he.1
    have hh := density_pair he (by norm_num : (1:ℝ) ∈ Icc (-1:ℝ) 1)
      (by norm_num : (1:ℝ) ∈ Icc (-1:ℝ) 1) T hT
    rw [risk, risk, fair, show target e 1 1 = 1 by unfold target; ring,
      show target e (-1) (-1) = -1 by unfold target; ring]
    rw [mul_one] at hh
    exact prior_square ⟨by positivity, hd⟩ hh.1 hh.2 _
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨x,y⟩ := z
    rw [risk,risk,fair]
    linarith only [ih p x (read T i true) (by rw [flips_read]; omega),
      ih q y (read T i false) (by rw [flips_read]; omega),
      likelihood_split e 1 1 T i, likelihood_split e (-1) (-1) T i]

/-- Guaranteed paired payoff of eD/2 on every fair sampling tree. -/
theorem paired_tree (m r : ℕ) {e a b : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (p : Policy m r) (T : Tape) (hT : flips T + r = m) :
    e^2*((target e a b * b/2 - 1/4 - 3*(e*2^m))*fair m (fun U => D U ^ 2) r p T -
      2*(e*2^m)) ≤ fair m (paired e a b) r p T := by
  induction r generalizing T with
  | zero =>
    obtain ⟨hx,hy⟩ := density_pair he ha hb T hT
    rw [fair, fair, paired, prize, prize,
      show target e (-a) (-b) = -target e a b by unfold target; ring]
    exact paired_square he.1 (mul_nonneg he.1 (by positivity)) (target_abs he ha hb) hx hy
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    rw [fair,fair]
    linarith only [ih p (read T i true) (by rw [flips_read]; omega),
      ih q (read T i false) (by rw [flips_read]; omega)]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Uniform short-cap asymptotics

For every growing or fixed positive cap m with e 2^m tending to zero, the
signed minimax gain is asymptotic to e² V_m / 4. The estimates allow
arbitrary interleaving, real terminal payments and private randomization.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

theorem V_growth {m : ℕ} (hm : 1 ≤ m) : 4 ≤ V m ∧ V m ≤ 4*2^m := by
  constructor
  · have h : Monotone V := monotone_nat_of_le_succ V_step
    exact (by norm_num [V] : (4:ℝ) ≤ V 1).trans (h hm)
  · have h : |(-1/2 : ℝ)^m| ≤ (2:ℝ)^m := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by norm_num) _
    unfold V
    linarith only [(abs_le.mp h).1, show (0:ℝ) ≤ 2^m by positivity]

private theorem target_small {e a b u : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) (hu : 2*u ≤ e) :
    target e a b ^ 2 - 2*u*target e a b*b ≤ 1 - 2*u := by
  have ha' : a^2 ≤ 1 := by simpa using (sq_le_sq.mpr
    (show |a| ≤ |(1:ℝ)| by simpa using abs_le.mpr ha))
  have hb' : b^2 ≤ 1 := by simpa using (sq_le_sq.mpr
    (show |b| ≤ |(1:ℝ)| by simpa using abs_le.mpr hb))
  have hab : a*b ≤ 1 := by nlinarith [sq_nonneg (a-b)]
  have he₀ := he.1
  have hu₀ : 0 ≤ e-u := by linarith
  have he₁ : 0 ≤ 1-e := by linarith [he.2]
  unfold target
  linarith only [mul_le_mul_of_nonneg_left ha' (sq_nonneg (1-e)),
    mul_le_mul_of_nonneg_left hab (mul_nonneg he₁ hu₀),
    mul_le_mul_of_nonneg_left hb' (mul_nonneg he₀ (sub_nonneg.mpr hu))]

theorem short_achievable {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (hd : e*2^m ≤ 1/6) :
    e^2*V m*(1/4 - 4*(e*2^m)) ∈ improvements m e := by
  obtain ⟨p,hp⟩ := (optimal_fair_policy m).1
  dsimp only at hp
  refine ⟨_, paired_risk m p e, ?_⟩
  intro a ha b hb
  have he₀ := he.1
  have ht := paired_tree m m he ha hb p [] (by simp [flips])
  rw [hp] at ht
  have hu : 2*(e^2*V m/4) ≤ e := by
    linarith only [he₀, mul_le_mul_of_nonneg_left hd he₀,
      mul_le_mul_of_nonneg_left (V_growth hm).2 (sq_nonneg e)]
  linarith only [ht,target_small he ha hb hu,
    mul_le_mul_of_nonneg_right (V_growth hm).1 (show 0 ≤ e^3*2^m by positivity),
    show 0 ≤ e^3*2^m by positivity]

theorem short_prior {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (hd : e*2^m ≤ 1/6) :
    ∀ g ∈ improvements m e, g ≤ e^2*V m*(1/4 + 6*(e*2^m)) := by
  rintro g ⟨f,hf,hu⟩
  have he₀ := he.1
  have h : 1 - (f 1 1 + f (-1) (-1))/2 ≤
      e^2*( (1/4 + 2*(e*2^m))*V m + 16*(e*2^m)) := by
    apply hf.prior
    intro p z
    have hh := prior_tree m m he hd p z [] (by simp [flips])
    have hu := mul_le_mul_of_nonneg_left (fair_bound m m p)
      (show 0 ≤ e^2*(1/4 + 2*(e*2^m)) by positivity)
    rw [show likelihood e 1 1 [] = 1 by rfl, show likelihood e (-1) (-1) [] = 1 by rfl] at hh
    linarith only [hu,hh]
  linarith only [h, hu 1 (by norm_num) 1 (by norm_num), hu (-1) (by norm_num) (-1) (by norm_num),
    mul_le_mul_of_nonneg_right (V_growth hm).1 (show 0 ≤ e^3*2^m by positivity)]


/-- Explicit relative error bounds with an absolute constant. -/
theorem short_bounds {m : ℕ} (hm : 1 ≤ m) {e : ℝ} (he : 0 < e) (hd : e*2^m ≤ 1/6) :
    1 - 16*(e*2^m) ≤ hardGain m e / (e^2*V m/4) ∧
    hardGain m e / (e^2*V m/4) ≤ 1 + 24*(e*2^m) := by
  have he' : e ∈ Icc (0:ℝ) (1/2) :=
    ⟨he.le, by linarith only [hd, le_mul_of_one_le_right he.le (show (1:ℝ) ≤ 2^m by exact one_le_pow₀ (by norm_num))]⟩
  have h₀ : 0 < V m := by linarith only [(V_growth hm).1]
  have h₁ := short_achievable hm he' hd
  have h₂ := short_prior hm he' hd
  have hl := le_csSup (show BddAbove (improvements m e) from ⟨_,h₂⟩) h₁
  have hr := csSup_le ⟨_,h₁⟩ h₂
  unfold hardGain
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hr]

/-- Short-tape assertion of Theorem 1, with no restriction on how the cap varies. -/
theorem growing_short_cap {ι : Type*} {l : Filter ι} (m : ι → ℕ) (e : ι → ℝ)
    (hm : ∀ᶠ i in l, 1 ≤ m i) (he : ∀ᶠ i in l, 0 < e i)
    (hd : Tendsto (fun i => e i * 2^m i) l (𝓝 0)) :
    Tendsto (fun i => hardGain (m i) (e i) / ((e i)^2*V (m i)/4)) l (𝓝 1) := by
  have hl : Tendsto (fun i => 1 - 16*(e i * 2^m i)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := l)).sub (hd.const_mul 16)
  have hr : Tendsto (fun i => 1 + 24*(e i * 2^m i)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := l)).add (hd.const_mul 24)
  have h := hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
  · filter_upwards [hm,he,h] with i h₀ h₁ h₂ using (short_bounds h₀ h₁ h₂.le).1
  · filter_upwards [hm,he,h] with i h₀ h₁ h₂ using (short_bounds h₀ h₁ h₂.le).2

end ThresholdHC.SharpConstants.Sparse
end
