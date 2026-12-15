import ThresholdHC.SharpConstants.SparseScreen
import ThresholdHC.SharpConstants.SparseShort

/-!
# Rare deterministic coins. A bound for the common-sign prior

Relative to the reference experiment in which the common coins are fair,
both signs of the common bias have geometric mean likelihood at least
(1 − 4 e⁴)^m. This pathwise affinity estimate avoids introducing the types
of the coins into the observable histories.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set MeasureTheory

/-- Single-label density with fair common coins and unbiased rare signs. -/
def blend (e : ℝ) (w : List Bool) : ℝ :=
  (1-e) + e * (word (1/2) w + word (-1/2) w)/2

def blendLaw (e : ℝ) (T : Tape) : ℝ := (T.map (blend e)).prod

theorem blend_split (e : ℝ) (T : Tape) (i : ℕ) :
    (blendLaw e (read T i true) + blendLaw e (read T i false))/2 = blendLaw e T := by
  have he : blendLaw e (T[i]?.getD [] :: T.eraseIdx i) = blendLaw e T := by
    by_cases h : i < T.length
    · rw [List.getElem?_eq_getElem h, Option.getD_some]
      exact ((List.getElem_cons_eraseIdx_perm h).map (blend e)).prod_eq
    · rw [List.getElem?_eq_none (by omega), Option.getD_none, List.eraseIdx_of_length_le (by omega)]
      simp only [blendLaw, List.map_cons, List.prod_cons, blend, word]
      ring
  refine Eq.trans ?_ he
  simp only [read, blendLaw, List.map_cons, List.prod_cons, blend, word]
  ring

private theorem word_nonneg (w : List Bool) {d : ℝ} (hd : d ∈ Icc (-1/2:ℝ) (1/2)) :
    0 ≤ word d w := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    cases b <;> rw [word] <;> exact mul_nonneg (by linarith [hd.1,hd.2]) ih

private theorem common_word (w : List Bool) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) :
    0 < word (e^2) w ∧ 0 < word (-(e^2)) w ∧
    word (e^2) w * word (-(e^2)) w = (1-4*e^4)^w.length := by
  induction w with
  | nil => simp [word]
  | cons b w ih =>
    have h : e^2 ≤ 1/4 := by nlinarith [he.1, he.2]
    cases b <;> rw [word, word, List.length_cons, pow_succ _ w.length, ← ih.2.2] <;>
      exact ⟨mul_pos (by nlinarith [sq_nonneg e]) ih.1,
        mul_pos (by nlinarith [sq_nonneg e]) ih.2.1, by ring⟩

private theorem blend_ineq {p n e r : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hu : p*n ≤ 1) (he : 0 ≤ e) (hr : 0 ≤ r) :
    ((e+r)*(p*n))^2 ≤ (e*p+r)*(e*n+r) := by
  have hv : 0 ≤ p*n := by positivity
  have hs : 2*p*n ≤ p+n := by
    have hh := mul_le_of_le_one_right hv hu
    by_contra! h
    nlinarith only [hh, sq_nonneg (p-n),
      mul_lt_mul_of_pos_left h (show 0 < 2*p*n + (p+n) by positivity)]
  have hw : (p*n)^2 ≤ p*n := by nlinarith only [mul_le_of_le_one_right hv hu]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg e),
    mul_le_mul_of_nonneg_left (hw.trans hu) (sq_nonneg r),
    mul_le_mul_of_nonneg_left (show 2*(p*n)^2 ≤ p+n by linarith only [hs,hw])
      (show 0 ≤ e*r by positivity)]

private theorem factor_affinity (w : List Bool) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) :
    0 < factor e 1 0 w ∧ 0 < factor e (-1) 0 w ∧
    (blend e w * (1-4*e^4)^w.length)^2 ≤ factor e 1 0 w * factor e (-1) 0 w := by
  obtain ⟨hp,hn,hpn⟩ := common_word w he
  let r := e * (word (1/2) w + word (-1/2) w)/2
  have hr : 0 ≤ r := div_nonneg (mul_nonneg he.1
    (add_nonneg (word_nonneg _ (by norm_num)) (word_nonneg _ (by norm_num)))) (by norm_num)
  have he' : 0 < 1-e := by linarith [he.2]
  have hu : word (e^2) w * word (-(e^2)) w ≤ 1 := by
    rw [hpn]
    have h : e^4 ≤ (1/2:ℝ)^4 := pow_le_pow_left₀ he.1 he.2 _
    exact pow_le_one₀ (by linarith) (by linarith [show 0 ≤ e^4 by positivity])
  rw [show factor e 1 0 w = (1-e)*word (e^2) w+r by unfold factor r; ring,
    show factor e (-1) 0 w = (1-e)*word (-(e^2)) w+r by unfold factor r; ring, ← hpn]
  exact ⟨by positivity,by positivity,blend_ineq hp hn hu he'.le hr⟩

theorem tape_affinity (T : Tape) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) :
    0 < likelihood e 1 0 T ∧ 0 < likelihood e (-1) 0 T ∧
    (blendLaw e T * (1-4*e^4)^flips T)^2 ≤ likelihood e 1 0 T * likelihood e (-1) 0 T := by
  induction T with
  | nil => simp [likelihood,blendLaw,flips]
  | cons w T ih =>
    obtain ⟨hp,hn,hw⟩ := factor_affinity w he
    rw [show flips (w::T) = w.length + flips T by simp [flips], pow_add]
    change 0 < factor e 1 0 w * likelihood e 1 0 T ∧
      0 < factor e (-1) 0 w * likelihood e (-1) 0 T ∧
      (blend e w * blendLaw e T * _)^2 ≤ (factor e 1 0 w * likelihood e 1 0 T) *
        (factor e (-1) 0 w * likelihood e (-1) 0 T)
    refine ⟨mul_pos hp ih.1, mul_pos hn ih.2.1, ?_⟩
    rw [mul_mul_mul_comm (blend e w), mul_pow, mul_mul_mul_comm (factor e 1 0 w)]
    exact mul_le_mul hw ih.2.2 (sq_nonneg _) (by positivity)

theorem affinity_loss {x y c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hc : c^2 ≤ x*y) (z t : ℝ) :
    t^2*(2*c - (x+y)/2) ≤ (x*(z-t)^2 + y*(z-(-t))^2)/2 := by
  apply le_of_mul_le_mul_left _ (show 0 < x+y by positivity)
  linarith only [sq_nonneg ((x+y)*z - (x-y)*t), sq_nonneg ((x+y-2*c)*t),
    mul_le_mul_of_nonneg_left hc (sq_nonneg t)]

theorem common_tree (m r : ℕ) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    (p : Policy m r) (z : Pay r) (T : Tape) (hT : flips T + r = m) :
    (1-e)^2*(2*(blendLaw e T * (1-4*e^4)^m) -
      (likelihood e 1 0 T + likelihood e (-1) 0 T)/2) ≤
    (risk e 1 0 m r p z T + risk e (-1) 0 m r p z T)/2 := by
  induction r generalizing T with
  | zero =>
    rw [risk, risk, show target e 1 0 = 1-e by unfold target; ring,
      show target e (-1) 0 = -(1-e) by unfold target; ring]
    obtain ⟨hp,hn,ha⟩ := tape_affinity T he
    rw [show flips T = m by omega] at ha
    exact affinity_loss hp hn ha _ _
  | succ r ih =>
    obtain ⟨i,p,q⟩ := p
    obtain ⟨x,y⟩ := z
    rw [risk,risk,← blend_split e T i,← likelihood_split e 1 0 T i,
      ← likelihood_split e (-1) 0 T i]
    linarith only [ih p x (read T i true) (by rw [flips_read]; omega),
      ih q y (read T i false) (by rw [flips_read]; omega)]


theorem common_risk {m : ℕ} {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2))
    {f : ℝ → ℝ → ℝ} (hf : Risks m e f) :
    (1-e)^2*(2*(1-4*e^4)^m - 1) ≤ (f 1 0 + f (-1) 0)/2 := by
  induction hf with
  | tree p z =>
    have h := common_tree m m he p z [] (by simp [flips])
    rw [show blendLaw e [] = 1 by rfl, show likelihood e 1 0 [] = 1 by rfl,
      show likelihood e (-1) 0 [] = 1 by rfl] at h
    linarith only [h]
  | reflect _ ih =>
    simp only [neg_neg,neg_zero]
    linarith only [ih]
  | average _ _ ih₁ ih₂ => linarith only [ih₁,ih₂]
  | @random Ω _ μ _ f _ hi ih =>
    have ha := hi 1 (by norm_num) 0 (by norm_num)
    have hb := hi (-1) (by norm_num) 0 (by norm_num)
    let c := 2*((1-e)^2*(2*(1-4*e^4)^m - 1))
    have ht := integral_mono (μ := μ) (integrable_const c) (ha.add hb)
      (show (fun _ : Ω => c) ≤ (fun ω => f ω 1 0) + (fun ω => f ω (-1) 0) from
        fun ω => by simp only [Pi.add_apply, c]; linarith only [ih ω])
    simp only [Pi.add_apply,c] at ht
    rw [integral_add ha hb, integral_const, probReal_univ, one_smul] at ht
    linarith only [ht]

/-- Every privately randomized rule obeys the common-sign information bound. -/
theorem long_prior (m : ℕ) {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/2)) :
    ∀ g ∈ improvements m e, g ≤ 2*e + 8*m*e^4 := by
  rintro g ⟨f,hf,hu⟩
  have hh : 1 - 4*m*e^4 ≤ (1-4*e^4)^m := by
    have h : e^4 ≤ (1/2:ℝ)^4 := pow_le_pow_left₀ he.1 he.2 _
    have ha := one_add_mul_le_pow (show (-2:ℝ) ≤ -(4*e^4) by linarith) m
    rw [← sub_eq_add_neg] at ha
    linarith only [ha]
  have hs : (1-e)^2 ≤ 1 := by nlinarith [he.1,he.2]
  linarith only [common_risk he hf, hu 1 (by norm_num) 0 (by norm_num),
    hu (-1) (by norm_num) 0 (by norm_num),
    mul_le_mul_of_nonneg_left hh (sq_nonneg (1-e)), sq_nonneg e,
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (m:ℝ)*e^4 by positivity)]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Staged unanimity trials as finite sampling trees

Each stage screens a fresh label for r+1 unanimous bits. On failure it
restarts. On success it spends n additional flips checking that same label,
pays a fixed multiple of its sign only if still unanimous, and ends the search.
This implements the screen even on the last allowed bit of a hard cap.
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse

/-- A fresh experiment with a given risk, after any history. -/
def Play (e : ℝ) (m r : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : Tape, T.length + r ≤ m+1 → ∃ p : Policy m r, ∃ z : Pay r, ∀ a b,
    risk e a b m r p z T = likelihood e a b T * g a b

private def Active (e : ℝ) (m r : ℕ) (w : List Bool) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ T : Tape, T.length + r ≤ m → ∃ p : Policy m r, ∃ z : Pay r, ∀ a b,
    risk e a b m r p z (w::T) = likelihood e a b T * g a b

variable {e : ℝ} {m r : ℕ} {f g : ℝ → ℝ → ℝ} {w : List Bool}

theorem Play.extend (h : Play e m r g) {s : ℕ} (hrs : r ≤ s) : Play e m s g := by
  induction s,hrs using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    intro T ht
    have hu (b : Bool) : (read T 0 b).length + k ≤ m+1 := by
      simp only [read,List.length_cons,List.length_eraseIdx]
      split <;> omega
    obtain ⟨p,x,hx⟩ := ih _ (hu true)
    obtain ⟨q,y,hy⟩ := ih _ (hu false)
    refine ⟨(0,p,q),(x,y), fun a b => ?_⟩
    rw [risk,Fin.val_zero,hx,hy,← add_mul,← likelihood_split e a b T 0]
    ring

theorem Play.constant (e : ℝ) (m r : ℕ) (z : ℝ) :
    Play e m r (fun a b => (z - target e a b)^2) := by
  apply Play.extend (r := 0) _ (Nat.zero_le _)
  exact fun T _ => ⟨(), z, fun a b => rfl⟩

private theorem Play.active (h : Play e m r g) (w : List Bool) :
    Active e m r w (fun a b => factor e a b w * g a b) := by
  intro T ht
  obtain ⟨p,x,hx⟩ := h (w::T) (by simp; omega)
  refine ⟨p,x,fun a b => ?_⟩
  rw [hx,show likelihood e a b (w::T) = factor e a b w * likelihood e a b T by rfl]
  ring

private theorem Active.step (hp : Active e m r (true::w) f)
    (hq : Active e m r (false::w) g) : Active e m (r+1) w (fun a b => (f a b + g a b)/2) := by
  intro T ht
  obtain ⟨p,x,hx⟩ := hp T (by omega)
  obtain ⟨q,y,hy⟩ := hq T (by omega)
  refine ⟨(0,p,q),(x,y), fun a b => ?_⟩
  rw [risk]
  change (risk e a b m r p x ((true::w)::T) + risk e a b m r q y ((false::w)::T))/2 = _
  rw [hx,hy]
  ring

private theorem Active.fresh (hp : Active e m r [true] f) (hq : Active e m r [false] g) :
    Play e m (r+1) (fun a b => (f a b + g a b)/2) := by
  intro T ht
  obtain ⟨p,x,hx⟩ := hp T (by omega)
  obtain ⟨q,y,hy⟩ := hq T (by omega)
  refine ⟨(⟨m,by omega⟩,p,q),(x,y), fun a b => ?_⟩
  rw [risk]
  simp only [read,List.getElem?_eq_none (show T.length ≤ m by omega), Option.getD_none,
    List.eraseIdx_of_length_le (show T.length ≤ m by omega),hx,hy]
  ring

private theorem Active.keep (bit : Bool) (k : ℕ) (hf : Play e m r f)
    (hg : Active e m r (List.replicate k bit ++ w) g) :
    Active e m (r+k) w (fun a b => factor e a b w * f a b +
      (g a b - factor e a b (List.replicate k bit ++ w) * f a b)/2^k) := by
  induction k generalizing w with
  | zero =>
    simp only [List.replicate_zero,List.nil_append] at hg
    convert hg using 1
    funext a b
    simp
  | succ k ih =>
    rw [List.replicate_succ',List.append_assoc] at hg ⊢
    have hp := ih (w := bit::w) hg
    have hq := (hf.extend (Nat.le_add_right r k)).active ((!bit)::w)
    cases bit with
    | true =>
      convert hp.step hq using 1
      funext a b
      simp only [Bool.not_true,List.singleton_append]
      rw [pow_succ]
      have h := factor_split e a b w
      rw [show factor e a b w =
        (factor e a b (true::w) + factor e a b (false::w))/2 by linarith only [h]]
      ring
    | false =>
      convert hq.step hp using 1
      funext a b
      simp only [Bool.not_false,List.singleton_append]
      rw [pow_succ]
      have h := factor_split e a b w
      rw [show factor e a b w =
        (factor e a b (true::w) + factor e a b (false::w))/2 by linarith only [h]]
      ring

/-- Probability of the indicated unanimous sequence. -/
def runProb (e a b : ℝ) (s : Bool) (k : ℕ) : ℝ :=
  factor e a b (List.replicate k s) / 2^k

private theorem screen (s : Bool) (k n : ℕ) (t : ℝ) (hf : Play e m r f) (hn : n ≤ r) :
    Active e m (r+k) [s] (fun a b => factor e a b [s] * f a b +
      2 * runProb e a b s (k+1) * (target e a b ^ 2 - f a b) +
      2 * runProb e a b s (k+1+n) *
        ((t-target e a b)^2 - target e a b ^ 2)) := by
  have h₀ : Play e m (r-n) (fun a b => target e a b ^ 2) := by
    simpa using Play.constant e m (r-n) 0
  let W := List.replicate k s ++ [s]
  have h₁ := Active.keep (w := W) s n h₀
    ((Play.constant e m (r-n) t).active (List.replicate n s ++ W))
  rw [Nat.sub_add_cancel hn] at h₁
  convert Active.keep (w := [s]) s k hf h₁ using 1
  funext a b
  unfold runProb
  rw [show List.replicate (k+1) s = W by simp only [W,List.replicate_succ'],
      show List.replicate (k+1+n) s = List.replicate n s ++ W by
        rw [Nat.add_comm _ n, List.replicate_add, List.replicate_succ'] ]
  rw [pow_add _ (k+1) n,pow_succ]
  unfold W
  ring


def screenProb (e a b : ℝ) (k : ℕ) : ℝ :=
  runProb e a b true (k+1) + runProb e a b false (k+1)

def screenGain (e a b t : ℝ) (k n : ℕ) : ℝ :=
  runProb e a b true (k+1+n) * (2*t*target e a b - t^2) +
  runProb e a b false (k+1+n) * (-(2*t*target e a b) - t^2)

def scanGain (e a b t : ℝ) (k n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => screenGain e a b t k n + (1-screenProb e a b k) * scanGain e a b t k n j

/-- At most j screens and one full verification fit into n+j(k+1) flips. -/
theorem scan_play (e t : ℝ) (m k n j : ℕ) :
    Play e m (n+j*(k+1)) (fun a b => target e a b ^ 2 - scanGain e a b t k n j) := by
  induction j with
  | zero => simpa [scanGain] using Play.constant e m n 0
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    have hn := Nat.le_add_right n (j*(k+1))
    have h := (screen true k n t ih hn).fresh (screen false k n (-t) ih hn)
    convert h using 1
    funext a b
    rw [scanGain,screenGain,screenProb]
    have hu := factor_split e a b []
    have hv : factor e a b [false] = 2-factor e a b [true] := by
      rw [show factor e a b [] = 1 by unfold factor; simp only [word]; ring] at hu
      linarith only [hu]
    rw [hv]
    ring

theorem scan_risks (e t : ℝ) (m k n j : ℕ) (hm : n+j*(k+1) ≤ m) :
    Risks m e (fun a b => target e a b ^ 2 - scanGain e a b t k n j) := by
  obtain ⟨p,z,hz⟩ := (scan_play e t m k n j).extend hm [] (by simp)
  convert Risks.tree (e := e) p z using 1
  funext a b
  rw [hz]
  simp [likelihood]

end ThresholdHC.SharpConstants.Sparse
end

/-!
# Rare deterministic coins. Uniform gain from a finite sequence of screens
-/

noncomputable section
namespace ThresholdHC.SharpConstants.Sparse
open Set Filter Topology

private theorem repeated_word (s : Bool) (k : ℕ) (d : ℝ) :
    word d (List.replicate k s) = (if s then 1+2*d else 1-2*d)^k := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [List.replicate_succ, pow_succ', ← ih]
    cases s <;> rfl

theorem run_moments (e a b : ℝ) (k : ℕ) :
    runProb e a b true (k+1) + runProb e a b false (k+1) = trialSecond e k ∧
    runProb e a b true (k+1) - runProb e a b false (k+1) = trialMean e a b k := by
  simp only [runProb,factor,repeated_word,trialMean,trialSecond,
    ite_true,Bool.false_eq_true,ite_false,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  rw [show (1:ℝ)+2*(1/2)=2 by norm_num, show (1:ℝ)-2*(1/2)=0 by norm_num,
    show (1:ℝ)+2*(-1/2)=0 by norm_num,show (1:ℝ)-2*(-1/2)=2 by norm_num,
    zero_pow (Nat.succ_ne_zero k),
    show (1:ℝ)+2*e^2 = (1/2+e^2)*2 by ring, show (1:ℝ)-2*e^2 = (1/2-e^2)*2 by ring,
    mul_pow,mul_pow]
  constructor <;> field_simp <;> ring

/-- Expected number of attempted screens in the finite geometric search. -/
def attempts (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1+(1-s)*attempts s j

theorem attempts_bound {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (j : ℕ) :
    attempts s j ∈ Icc (0:ℝ) j := by
  induction j with
  | zero => simp [attempts]
  | succ j ih =>
    rw [attempts,Nat.cast_succ]
    have hn := sub_nonneg.mpr hs.2
    have hu : 1-s ≤ 1 := by linarith [hs.1]
    constructor
    · exact add_nonneg zero_le_one (mul_nonneg hn ih.1)
    · linarith only [ih.2,mul_le_of_le_one_left ih.1 hu]

theorem attempts_limit {ι : Type*} {l : Filter ι} {s : ι → ℝ} {a : ℝ}
    (hs : Tendsto s l (𝓝 a)) (j : ℕ) :
    Tendsto (fun i => attempts (s i) j) l (𝓝 (attempts a j)) := by
  induction j with
  | zero => exact tendsto_const_nhds
  | succ j ih =>
    simp only [attempts]
    exact ((hs.const_sub _).mul ih).const_add _

theorem attempts_zero (j : ℕ) : attempts 0 j = j := by
  induction j with
  | zero => simp [attempts]
  | succ j ih => simp [attempts,ih,add_comm]

theorem scan_moments (e a b t : ℝ) (k n j : ℕ) :
    scanGain e a b t k n j = attempts (trialSecond e k) j *
      (2*t*target e a b*trialMean e a b (k+n) - t^2*trialSecond e (k+n)) := by
  have hh : screenGain e a b t k n =
      2*t*target e a b*trialMean e a b (k+n) - t^2*trialSecond e (k+n) := by
    rw [screenGain, show k+1+n = k+n+1 by omega, ← (run_moments e a b _).1,
      ← (run_moments e a b _).2]
    ring
  induction j with
  | zero => simp [scanGain,attempts]
  | succ j ih =>
    rw [scanGain,attempts,hh,ih,screenProb,(run_moments e a b _).1]
    ring

theorem target_shrink {e a b v : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    target e a b ^ 2 - 2*target e a b*(e*b)*v ≤ 1 - 2*e*v + e^2 := by
  have h : |target e a b - e*v*b| ≤ 1-e*v := by
    have he₁ : 0 ≤ 1-e := by linarith [he.2]
    have he₂ : 0 ≤ e-e*v := by linarith only [mul_le_of_le_one_right he.1.le hv.2]
    rw [show target e a b - e*v*b = (1-e)*a + (e-e*v)*b by unfold target; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg he₁,abs_of_nonneg he₂]
    linarith only [mul_le_of_le_one_right he₁ (abs_le.mpr ha),
      mul_le_of_le_one_right he₂ (abs_le.mpr hb)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  have hv₂ : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ hv.1 hv.2 2
  linarith only [hs,mul_le_mul_of_nonneg_left hv₂ (sq_nonneg e),sq_nonneg (e*v*b)]

private theorem scan_gain_bound {e a b t A M S : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) (hv : A*t ∈ Icc (0:ℝ) 1)
    (hM : |M-e*b| ≤ S-e) :
    (2*t-t^2)*A*e - e^2 - 3*(S-e) ≤
      1 - (target e a b ^ 2 - A*(2*t*target e a b*M - t^2*S)) := by
  have h := target_shrink he ha hb hv
  have hu : 0 ≤ S-e := (abs_nonneg _).trans hM
  have hy := target_abs (e := e) ⟨he.1.le,he.2.le⟩ ha hb
  have hm : |A*t*target e a b*(M-e*b)| ≤ S-e := by
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right hv.1 hy).trans hv.2)).trans hM
  have ht₂ : A*t*t ≤ 1 := (mul_le_of_le_one_right hv.1 ht.2).trans hv.2
  linarith only [h, (abs_le.mp hm).1, mul_le_mul_of_nonneg_right ht₂ hu]

theorem scan_achievable {e : ℝ} (he : e ∈ Ioo (0:ℝ) (1/2))
    {m k n j : ℕ} (hm : n+j*(k+1) ≤ m) (hj : 0 < j) (hs : trialSecond e k ∈ Icc (0:ℝ) 1) :
    ((2*(j:ℝ)⁻¹ - ((j:ℝ)⁻¹)^2)*attempts (trialSecond e k) j*e -
      e^2 - 3*(trialSecond e (k+n)-e)) ∈ improvements m e := by
  have h₀ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have ht : (j:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ h₀⟩
  have hv : attempts (trialSecond e k) j * (j:ℝ)⁻¹ ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hx,hy⟩ := attempts_bound hs j
    rw [← div_eq_mul_inv]
    exact ⟨by positivity,(div_le_one (by positivity)).mpr hy⟩
  refine ⟨_,scan_risks e (j:ℝ)⁻¹ m k n j hm, fun a ha b hb => ?_⟩
  rw [scan_moments]
  exact scan_gain_bound he ha hb ht hv (trialMean_bound he ha hb _).1

end ThresholdHC.SharpConstants.Sparse
end
