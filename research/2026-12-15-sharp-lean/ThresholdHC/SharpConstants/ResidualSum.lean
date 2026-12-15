import ThresholdHC.SharpConstants.ResidualData
import ThresholdHC.SharpConstants.HeatProduct

/-!
# Reduction to two symmetric exits at each depth

A certificate locates the parent balance and bounds the even and odd
parts of the payment separately. All gaps share the same two bounds.
-/
namespace ThresholdHC.SharpConstants.Residual
open Finset

def up (n : ℕ) := (n + (rows n).1) / 2 + 1
def down (n : ℕ) := (n - (rows n).1) / 2

noncomputable section

def bound (x : ℝ) (n : ℕ) : ℝ :=
  let p := heatLike x (up n) (down n)
  let q := heatLike x (down n) (up n)
  x*(p+q)*((rows n).2.1:ℝ) + (p-q)*((rows n).2.2:ℝ)

theorem index (n : ℕ) (h : EarlyBounds n) :
    up n + down n = n+1 ∧ down n < up n ∧ up n - down n = (rows n).1+1 := by
  change (rows n).1 ≤ n ∧ (rows n).1 % 2 = n % 2 ∧ _ at h
  obtain ⟨hl, hp, _⟩ := h
  unfold up down
  omega

private theorem stop (x : ℝ) {n i j : ℕ} (h : i+j=n+1) :
    heatStop x n i j =
      heatLike x i j * (heatArrival n (heatAbs i j) - heatMass (n+1) (heatAbs i j)) := by
  rw [heatStop, heatIncoming_eq _ _ _ _ h, mul_assoc, mul_sub, mul_one, heatContinue_mass]

private theorem vanish (x : ℝ) {n i j : ℕ} (h : EarlyBounds n)
    (ht : i+j=n+1) (hi : i ≠ up n) (hj : i ≠ down n) : heatStop x n i j = 0 := by
  have ⟨_,_,he,_⟩ := h
  obtain ⟨ha,hb,hc⟩ := index n h
  rw [stop x ht]
  suffices hh : heatMass (n+1) (heatAbs i j) = heatArrival n (heatAbs i j) by
    rw [hh, sub_self, mul_zero]
  apply le_antisymm (heatMass_le_arrival _ _)
  by_contra! hlt
  cases hs : heatAbs i j with
  | zero => rw [hs, heatArrival_zero] at hlt; exact (lt_irrefl _ hlt)
  | succ k =>
    rw [hs] at hlt
    unfold heatAbs at hs
    have hh : k = (rows n).1 := he k (by omega) (by omega) hlt
    omega

private theorem two (x : ℝ) {n : ℕ} (h : EarlyBounds n) (f : ℕ → ℕ → ℝ) :
    heatRow (n+1) (fun u v => heatStop x n u v * f u v) =
      heatStop x n (up n) (down n) * f (up n) (down n) +
      heatStop x n (down n) (up n) * f (down n) (up n) := by
  obtain ⟨ha,hb,_⟩ := index n h
  have hs : ({up n,down n} : Finset ℕ) ⊆ range (n+1+1) := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rw [mem_range]; omega
  unfold heatRow
  rw [← sum_subset hs (fun i hi hn => ?_), sum_pair hb.ne',
    show n+1-up n = down n by omega, show n+1-down n = up n by omega]
  simp only [mem_insert, mem_singleton, not_or] at hn
  change heatStop x n i (n+1-i) * f i (n+1-i) = 0
  have he : i+(n+1-i) = n+1 := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [vanish x h he hn.1 hn.2, zero_mul]

theorem ordered {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) {u v : ℕ} (hv : v ≤ u) :
    heatLike x v u ≤ heatLike x u v := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hv
  rw [heatLike,heatLike,pow_add,pow_add]
  have hm := pow_le_pow_left₀ (show 0 ≤ 1-x by linarith) (show 1-x ≤ 1+x by linarith) s
  have hh := mul_nonneg (pow_nonneg (show 0 ≤ 1+x by linarith) v)
    (pow_nonneg (show 0 ≤ 1-x by linarith) v)
  linarith only [mul_le_mul_of_nonneg_left hm hh]

set_option maxHeartbeats 1000000 in
theorem residual_le {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) {n : ℕ} (h : EarlyBounds n) :
    heatSharpResidual x n ≤ bound x n / 10^18 := by
  obtain ⟨ha,hb,hc⟩ := index n h
  have hv : |x| ≤ 1 := by rwa [abs_of_nonneg h₀]
  have hp := mul_nonneg h₀ (add_nonneg (heatLike_nonneg hv (up n) (down n))
    (heatLike_nonneg hv (down n) (up n)))
  have hq := sub_nonneg.mpr (ordered h₀ h₁ hb.le)
  have he : heatExitProb x n =
      heatStop x n (up n) (down n) + heatStop x n (down n) (up n) := by
    simpa [heatExitProb] using two x h (fun _ _ => 1)
  have hs : heatAbs (up n) (down n) = (rows n).1+1 := by unfold heatAbs; omega
  have hc' : (up n : ℝ) - down n = (rows n).1+1 := by
    rw [← Nat.cast_sub hb.le, hc]; push_cast; rfl
  have hm : (down n : ℝ) - up n = -((rows n).1+1:ℝ) := by linarith
  rw [heatSharpResidual, heatPaidSq, heatDisplacement, heatPaid, he, two x h, two x h,
    two x h, stop x ha, stop x (show down n + up n = n+1 by omega)]
  simp only [heatPay, heatAbs_symm (down n) (up n), hs, heatDir,
    hb, hb.not_gt, ite_true, ite_false, hc', hm]
  have ⟨_,_,_,ha',hb'⟩ := h
  unfold bound
  linarith only [mul_le_mul_of_nonneg_left ha' hp, mul_le_mul_of_nonneg_left hb' hq]

end

/-!
# An integer polynomial certificate for short blocks of exit depths

Use t = 2x/(1-x). On a block ending at depth M, remove a common
factor (1+t)^j * (1-x)^M using a lower bound j on the smaller count.
Only low-degree polynomials remain, even near depth 400.
-/

def plus : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | a :: xs, [] => a :: xs
  | a :: xs, b :: ys => (a+b) :: plus xs ys

def times (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: xs => (c*a) :: times c xs

/-- Multiply by c+t and add a constant carry. -/
def linear (c : ℤ) (carry : ℤ) : List ℤ → List ℤ
  | [] => [carry]
  | a :: xs => (carry+c*a) :: linear c a xs

def repeatLinear (c : ℤ) (p : List ℤ) : ℕ → List ℤ
  | 0 => p
  | m+1 => linear c 0 (repeatLinear c p m)

/-- Multiply the two upper bounds by nonnegative polynomials. -/
def rowPoly (n M j : ℕ) : List ℤ :=
  let v := repeatLinear 1 [1] (up n-j)
  let w := repeatLinear 1 [1] (down n-j)
  let even := 0 :: times (rows n).2.1 (plus v w)
  let odd := linear 2 0 (times (rows n).2.2 (plus v (times (-1) w)))
  times ((2:ℤ)^(n+1)) (repeatLinear 2 (plus even odd) (M-(n+1)))

def block (lo M j : ℕ) : ℕ → List ℤ
  | 0 => []
  | length+1 => plus (block lo M j length) (rowPoly (lo+length) M j)

/-- Verified by kernel reduction. A long negative stretch can instead
use `bothNonpos`, which never evaluates the polynomials. -/
def accepts (lo length j : ℕ) : Bool :=
  ((List.range length).all (fun i => decide (j ≤ down (lo+i)))) &&
  (block lo (lo+length) j length).all (fun c => decide (c ≤ 0))

def bothNonpos (lo length : ℕ) : Bool :=
  (List.range length).all fun i =>
    decide ((rows (lo+i)).2.1 ≤ 0) && decide ((rows (lo+i)).2.2 ≤ 0)

noncomputable section

def evalAt (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: xs => (a:ℝ) + t * evalAt t xs

theorem evalAt_plus (t : ℝ) (p q : List ℤ) :
    evalAt t (plus p q) = evalAt t p + evalAt t q := by
  induction p generalizing q with
  | nil => simp [plus,evalAt]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,evalAt]
    | cons b q =>
      rw [plus, evalAt, evalAt, evalAt, ih, Int.cast_add]
      ring

theorem evalAt_times (t : ℝ) (c : ℤ) (p : List ℤ) :
    evalAt t (times c p) = (c:ℝ) * evalAt t p := by
  induction p with
  | nil => simp [times,evalAt]
  | cons a p ih =>
    simp only [times,evalAt, ih, Int.cast_mul]
    ring

theorem evalAt_linear (t : ℝ) (c k : ℤ) (p : List ℤ) :
    evalAt t (linear c k p) = (k:ℝ) + (c+t)*evalAt t p := by
  induction p generalizing k with
  | nil => simp [linear,evalAt]
  | cons a p ih =>
    simp only [linear,evalAt, ih, Int.cast_add, Int.cast_mul]
    ring

theorem evalAt_repeat (t : ℝ) (c : ℤ) (p : List ℤ) (n : ℕ) :
    evalAt t (repeatLinear c p n) = (c+t)^n * evalAt t p := by
  induction n with
  | zero => simp [repeatLinear]
  | succ n ih =>
    rw [repeatLinear, evalAt_linear, ih, Int.cast_zero, zero_add, pow_succ]
    ring

theorem evalAt_nonpos {t : ℝ} (ht : 0 ≤ t) (p : List ℤ)
    (h : p.all (fun c => decide (c ≤ 0)) = true) : evalAt t p ≤ 0 := by
  induction p with
  | nil => simp [evalAt]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalAt]
    exact add_nonpos (by exact_mod_cast h.1) (mul_nonpos_of_nonneg_of_nonpos ht (ih h.2))

theorem evalAt_row (t : ℝ) (n M j : ℕ) :
    evalAt t (rowPoly n M j) =
      let v := (1+t)^(up n-j)
      let w := (1+t)^(down n-j)
      2^(n+1) * ((2+t)^(M-(n+1)) *
        (t * ((rows n).2.1:ℝ) * (v+w) + (2+t)*((rows n).2.2:ℝ)*(v-w))) := by
  simp only [rowPoly, evalAt_times, evalAt_repeat, evalAt_plus, evalAt_linear,
    evalAt, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
  ring

theorem evalAt_block (t : ℝ) (lo M j length : ℕ) :
    evalAt t (block lo M j length) =
      ∑ i ∈ Finset.range length, evalAt t (rowPoly (lo+i) M j) := by
  induction length with
  | zero => simp [block,evalAt]
  | succ n ih => rw [block,evalAt_plus,ih, Finset.sum_range_succ]

end

/-!
# Nonpositivity of the finite sum of heat residuals

The list of blocks contains (length, common exponent) pairs. The sentinel
400 denotes a block whose two columns are already nonpositive. Otherwise
each pair specifies a short polynomial test, with no numerical sampling.
-/

def testBlocks : ℕ → List (ℕ × ℕ) → Bool
  | lo, [] => decide (lo = 400)
  | lo, (len,j) :: tail =>
    decide (lo+len ≤ 400) &&
      (if j = 400 then bothNonpos lo len else accepts lo len j) &&
      testBlocks (lo+len) tail

def blocks : List (ℕ × ℕ) :=
  [(6, 0), (5, 2), (1, 4), (1, 4), (1, 5), (2, 5), (2, 6),
   (1, 7), (2, 7), (2, 8), (2, 9), (1, 10), (1, 400), (1, 11),
   (2, 11), (1, 400), (2, 12), (1, 400), (1, 14), (1, 400), (1, 15),
   (1, 400), (3, 15), (6, 400), (3, 19), (1, 400), (1, 21), (6, 400),
   (3, 24), (1, 400), (1, 26), (8, 400), (3, 30), (1, 400), (1, 32),
   (8, 400), (3, 36), (1, 400), (1, 38), (10, 400), (3, 43), (1, 400),
   (1, 45), (10, 400), (3, 50), (1, 400), (1, 52), (11, 400), (2, 58),
   (1, 400), (1, 59), (1, 400), (1, 60), (14, 400), (1, 67), (1, 400),
   (1, 68), (16, 400), (1, 76), (1, 400), (1, 77), (18, 400), (1, 86),
   (20, 400), (1, 96), (188, 400)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem blocksPass : testBlocks 0 blocks = true := by
  decide +kernel

private theorem like_factor {x t : ℝ} (ht : (1-x)*(1+t)=1+x)
    (u v j : ℕ) (hj : j ≤ u) :
    heatLike x u v = (1-x)^(u+v)*(1+t)^j*(1+t)^(u-j) := by
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj, pow_add, heatLike, ← ht, mul_pow]
  ring

private theorem scale_factor {x t : ℝ} (ht : (1-x)*(2+t)=2)
    (N M : ℕ) (hle : N ≤ M) :
    (1-x)^M * (2+t)^(M-N) * 2^N = (1-x)^N * 2^M := by
  calc
    _ = ((1-x)^N * (1-x)^(M-N)) * (2+t)^(M-N) * 2^N := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    _ = _ := by
      rw [mul_assoc ((1-x)^N), ← mul_pow, ht, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

set_option maxHeartbeats 1000000 in
private theorem row_identity {x t : ℝ} (ht : x*(2+t)=t)
    (h : ∀ n < 400, EarlyBounds n) (n M j : ℕ)
    (hn : n+1 ≤ M) (hM : M ≤ 400) (hj : j ≤ down n) :
    2^M*(2+t)*bound x n =
    (1-x)^M*(1+t)^j*evalAt t (rowPoly n M j) := by
  have ⟨hu,hd,_⟩ := index n (h n (by omega))
  have h₁ : (1-x)*(1+t)=1+x := by linarith
  have h₂ : (1-x)*(2+t)=2 := by linarith
  have h₃ (a : ℝ) : t*a = (2+t)*(x*a) := by rw [← mul_assoc, mul_comm _ x, ht]
  rw [evalAt_row]
  simp only [bound, like_factor h₁ _ _ j (hj.trans hd.le), like_factor h₁ _ _ j hj,
    hu, show down n + up n = n+1 by omega, h₃ ((rows n).2.1:ℝ)]
  let v := (1+t)^(up n-j)
  let w := (1+t)^(down n-j)
  let f := (2+t)*(x*((rows n).2.1:ℝ))*(v+w)+(2+t)*((rows n).2.2:ℝ)*(v-w)
  calc
    _ = ((1-x)^(n+1)*2^M)*(1+t)^j*f := by unfold f v w; ring
    _ = _ := by rw [← scale_factor h₂ (n+1) M hn]; unfold f v w; ring

private theorem block_nonpos {x t : ℝ} (ht : x*(2+t)=t) (ht₀ : 0 ≤ t)
    (h : ∀ n < 400, EarlyBounds n) {lo len j : ℕ}
    (hM : lo+len ≤ 400) (hpoly : accepts lo len j = true) (hx : x ≤ 1) :
    ∑ i ∈ range len, bound x (lo+i) ≤ 0 := by
  rw [accepts, Bool.and_eq_true] at hpoly
  have ⟨hj, he⟩ := hpoly
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hj
  have hn := evalAt_nonpos ht₀ _ he
  rw [evalAt_block] at hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(lo+len)*(2+t) by positivity)
  rw [mul_zero, mul_sum]
  calc
    _ = (1-x)^(lo+len)*(1+t)^j*
        ∑ i ∈ range len, evalAt t (rowPoly (lo+i) (lo+len) j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have hh := mem_range.mp hi
      exact row_identity ht h _ _ _ (by omega) hM (hj i hh)
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx) _) (by positivity)) hn

private theorem columns_nonpos {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1)
    (h : ∀ n < 400, EarlyBounds n) {lo len : ℕ}
    (hM : lo+len ≤ 400) (hcols : bothNonpos lo len = true) :
    ∑ i ∈ range len, bound x (lo+i) ≤ 0 := by
  simp only [bothNonpos, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hcols
  apply Finset.sum_nonpos
  intro i hi
  have hv : |x| ≤ 1 := by rwa [abs_of_nonneg h₀]
  have hi' := mem_range.mp hi
  have ⟨ha,hb⟩ := hcols i hi'
  have hd := (index (lo+i) (h _ (by omega))).2.1
  unfold bound
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₀
      (add_nonneg (heatLike_nonneg hv _ _) (heatLike_nonneg hv _ _))) (by exact_mod_cast ha))
    (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (ordered h₀ h₁ hd.le)) (by exact_mod_cast hb))

private theorem sum_bound {x t : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1)
    (ht : x*(2+t)=t) (ht₀ : 0 ≤ t)
    (h : ∀ n < 400, EarlyBounds n) (lo : ℕ) (ps : List (ℕ × ℕ))
    (hpass : testBlocks lo ps = true) :
    ∑ n ∈ range 400, bound x n ≤ ∑ n ∈ range lo, bound x n := by
  induction ps generalizing lo with
  | nil =>
    simp only [testBlocks, decide_eq_true_eq] at hpass
    rw [hpass]
  | cons p ps ih =>
    obtain ⟨len,j⟩ := p
    rw [testBlocks, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpass
    obtain ⟨⟨hM, hok⟩, htail⟩ := hpass
    apply (ih (lo+len) htail).trans
    rw [sum_range_add]
    apply add_le_of_nonpos_right
    split at hok
    · exact columns_nonpos h₀ h₁ h hM hok
    · exact block_nonpos ht ht₀ h hM hok h₁

theorem sum_nonpos (h : ∀ n < 400, EarlyBounds n) {x : ℝ}
    (h₀ : 0 < x) (hx : x ≤ 1) :
    ∑ n ∈ range 400, heatSharpResidual x n ≤ 0 := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [heatSharpResidual_one _ (by decide)]
    norm_num
  have hd := sub_pos.mpr hx'
  let t := 2*x/(1-x)
  have ht : x*(2+t)=t := by unfold t; field_simp; ring
  have hsum := sum_bound h₀.le hx ht (by unfold t; positivity) h 0 blocks blocksPass
  rw [range_zero, sum_empty] at hsum
  calc
    _ ≤ ∑ n ∈ range 400, bound x n / 10^18 :=
      sum_le_sum (fun n hn => residual_le h₀.le hx (h n (mem_range.mp hn)))
    _ ≤ 0 := by
      rw [← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg hsum (by positivity)

end ThresholdHC.SharpConstants.Residual
