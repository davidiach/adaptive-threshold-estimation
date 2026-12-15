import ThresholdHC.Universal.PackedSign
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Packed bivariate sign tests

The variables are evaluated at B and B^stride. The x-degree is
strictly below the stride at the final sign check. Every row occupies
its own block of digits. Intermediate arithmetic uses polynomials in
y with coefficients in ℤ[x], so intermediate x-degrees may be larger.
-/
namespace ThresholdHC.Universal.PackedGrid
open Finset Polynomial PackedSign

structure Code where
  z : ℤ
  dx : ℕ
  dy : ℕ
  h : ℤ

instance : Add Code := ⟨fun a b =>
  ⟨a.z+b.z, max a.dx b.dx, max a.dy b.dy, a.h+b.h⟩⟩
instance : Sub Code := ⟨fun a b =>
  ⟨a.z-b.z, max a.dx b.dx, max a.dy b.dy, a.h+b.h⟩⟩
instance : Mul Code := ⟨fun a b =>
  ⟨a.z*b.z, a.dx+b.dx, a.dy+b.dy,
    ((min a.dy b.dy : ℕ)+1:ℤ)*(((min a.dx b.dx : ℕ)+1:ℤ)*a.h*b.h)⟩⟩

def lit (i : ℕ) : Code := ⟨i,0,0,i⟩

def input (b : ℕ) : Code := ⟨base b,1,0,1⟩

def inputY (b stride : ℕ) : Code := ⟨(base b:ℤ)^stride,0,1,1⟩

def test (b stride : ℕ) (a : Code) : Bool :=
  let m := mask b (stride*(a.dy+1)-1)
  decide (a.dx < stride) && decide (a.h < (2:ℤ)^b) &&
    decide (((a.z + m).toNat &&& m) = m)

abbrev Grid := Polynomial (Polynomial ℤ)

def Rep (b stride : ℕ) (x y : ℝ) (a : Code) (v : ℝ) : Prop :=
  ∃ p : Grid, p.natDegree ≤ a.dy ∧ (∀ j, (p.coeff j).natDegree ≤ a.dx) ∧
    (∀ j i, |(p.coeff j).coeff i| ≤ a.h) ∧
    a.z = p.eval₂ (evalRingHom (base b:ℤ)) ((base b:ℤ)^stride) ∧
    v = p.eval₂ (eval₂RingHom (Int.castRingHom ℝ) x) y

theorem rep_lit (b s : ℕ) (x y : ℝ) (i : ℕ) : Rep b s x y (lit i) (i:ℝ) := by
  refine ⟨C (C (i:ℤ)), by simp [lit], ?_, ?_, by simp [lit], by simp⟩
  · intro j
    rw [coeff_C]
    split <;> simp [lit]
  · intro j k
    rw [coeff_C]
    split
    · rw [coeff_C]; split <;> simp [lit]
    · simp [lit]

theorem rep_input (b s : ℕ) (x y : ℝ) : Rep b s x y (input b) x := by
  refine ⟨C X, by simp [input], ?_, ?_, by simp [input], by simp⟩
  · intro j
    rw [coeff_C]
    split <;> simp [input]
  · intro j k
    rw [coeff_C]
    split
    · rw [coeff_X]; split <;> simp [input]
    · simp [input]

theorem rep_inputY (b s : ℕ) (x y : ℝ) : Rep b s x y (inputY b s) y := by
  refine ⟨X, by simp [inputY], ?_, ?_, by simp [inputY], by simp⟩
  · intro j
    rw [coeff_X]
    split <;> simp [inputY]
  · intro j k
    rw [coeff_X]
    split
    · rw [coeff_one]; split <;> simp [inputY]
    · simp [inputY]

variable {b stride : ℕ} {x y v w : ℝ} {a d : Code}

theorem Rep.add (ha : Rep b stride x y a v) (hd : Rep b stride x y d w) :
    Rep b stride x y (a+d) (v+w) := by
  obtain ⟨p,hp,hpx,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqx,hqc,ht,rfl⟩ := hd
  refine ⟨p+q, natDegree_add_le_of_le hp hq, ?_, ?_, ?_, by rw [eval₂_add]⟩
  · intro j
    rw [coeff_add]
    exact natDegree_add_le_of_le (hpx _) (hqx _)
  · intro j i
    rw [coeff_add, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hpc _ _) (hqc _ _))
  · rw [eval₂_add, ← hz, ← ht]
    rfl

theorem Rep.sub (ha : Rep b stride x y a v) (hd : Rep b stride x y d w) :
    Rep b stride x y (a-d) (v-w) := by
  obtain ⟨p,hp,hpx,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqx,hqc,ht,rfl⟩ := hd
  refine ⟨p-q, natDegree_sub_le_of_le hp hq, ?_, ?_, ?_, by rw [eval₂_sub]⟩
  · intro j
    rw [coeff_sub]
    exact natDegree_sub_le_of_le (hpx _) (hqx _)
  · intro j i
    rw [coeff_sub, coeff_sub]
    exact (abs_sub _ _).trans (add_le_add (hpc _ _) (hqc _ _))
  · rw [eval₂_sub, ← hz, ← ht]
    rfl

private theorem truncate {R : Type} [Ring R] {p q : R[X]} {D : ℕ}
    (hp : p.natDegree ≤ D) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (min j D+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (sum_subset (range_mono (by omega)) ?_).symm
  intro i hi h
  simp only [mem_range] at hi h
  simp [coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < i by omega)]

private theorem sum_bound {D j : ℕ} {H : ℤ} {f : ℕ → ℤ}
    (hH : 0 ≤ H) (h : ∀ i, |f i| ≤ H) :
    |∑ i ∈ range (min j D+1), f i| ≤ ((D:ℤ)+1)*H := by
  calc
    _ ≤ ∑ i ∈ range (min j D+1), |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (min j D+1), H := sum_le_sum fun i _ => h i
    _ ≤ ((D:ℤ)+1)*H := by
      rw [sum_const, card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (min_le_right j D)) hH

private theorem inner {p q : ℤ[X]} {A B : ℤ} {D : ℕ}
    (hp : p.natDegree ≤ D) (hpc : ∀ i, |p.coeff i| ≤ A)
    (hqc : ∀ i, |q.coeff i| ≤ B) (j : ℕ) :
    |(p*q).coeff j| ≤ ((D:ℤ)+1)*A*B := by
  have hA := (abs_nonneg _).trans (hpc 0)
  have hB := (abs_nonneg _).trans (hqc 0)
  rw [truncate hp, mul_assoc]
  refine sum_bound (mul_nonneg hA hB) fun i => ?_
  rw [abs_mul]
  exact mul_le_mul (hpc i) (hqc _) (abs_nonneg _) hA

private theorem outer {p q : Grid} {A B : ℤ} {D E F : ℕ}
    (hp : p.natDegree ≤ D)
    (hpx : ∀ j, (p.coeff j).natDegree ≤ E) (hqx : ∀ j, (q.coeff j).natDegree ≤ F)
    (hpc : ∀ j i, |(p.coeff j).coeff i| ≤ A) (hqc : ∀ j i, |(q.coeff j).coeff i| ≤ B)
    (j i : ℕ) : |((p*q).coeff j).coeff i| ≤ ((D:ℤ)+1)*(((min E F:ℕ)+1:ℤ)*A*B) := by
  have hA := (abs_nonneg _).trans (hpc 0 0)
  have hB := (abs_nonneg _).trans (hqc 0 0)
  rw [truncate hp, finsetSum_coeff]
  refine sum_bound (by positivity) fun k => ?_
  rcases le_total E F with he|hf
  · rw [min_eq_left he]
    exact inner (hpx k) (hpc k) (hqc _) i
  · rw [min_eq_right hf, mul_comm (p.coeff k), mul_right_comm _ A]
    exact inner (hqx _) (hqc _) (hpc _) i

theorem Rep.mul (ha : Rep b stride x y a v) (hd : Rep b stride x y d w) :
    Rep b stride x y (a*d) (v*w) := by
  obtain ⟨p,hp,hpx,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqx,hqc,ht,rfl⟩ := hd
  refine ⟨p*q, natDegree_mul_le_of_le hp hq, ?_, ?_, ?_, by rw [eval₂_mul]⟩
  · intro j
    rw [truncate hp]
    exact natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_mul_le_of_le (hpx k) (hqx _)
  · intro j i
    change |((p*q).coeff j).coeff i| ≤
      ((min a.dy d.dy : ℕ)+1:ℤ)*(((min a.dx d.dx : ℕ)+1:ℤ)*a.h*d.h)
    rcases le_total a.dy d.dy with h|h
    · rw [min_eq_left h]
      exact outer hp hpx hqx hpc hqc j i
    · rw [min_eq_right h, mul_comm p q, min_comm a.dx, mul_right_comm _ a.h]
      exact outer hq hqx hpx hqc hpc j i
  · rw [eval₂_mul, ← hz, ← ht]
    rfl

private theorem blocks (f : ℕ → ℤ) (s n : ℕ) :
    ∑ k ∈ range (s*n), f k = ∑ j ∈ range n, ∑ i ∈ range s, f (s*j+i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ _ n]

private noncomputable def digit (p : Grid) (s k : ℕ) := (p.coeff (k/s)).coeff (k%s)

private theorem digit_at (p : Grid) (s j i : ℕ) (hi : i < s) :
    digit p s (s*j+i) = (p.coeff j).coeff i := by
  unfold digit
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem flatten {p : Grid} {s n : ℕ} (hy : p.natDegree < n)
    (hx : ∀ j, (p.coeff j).natDegree < s) (B : ℤ) :
    p.eval₂ (evalRingHom B) (B^s) =
    ∑ k ∈ range (s*n), digit p s k * B^k := by
  rw [eval₂_eq_sum_range' _ hy, blocks]
  refine sum_congr rfl fun j _ => ?_
  rw [coe_evalRingHom, eval_eq_sum_range' (hx j), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [digit_at p s j i (mem_range.mp hi), pow_add, pow_mul, mul_right_comm, mul_assoc]

theorem Rep.nonneg (ha : Rep b stride x y a v) (ht : test b stride a = true)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ v := by
  obtain ⟨p,hp,hpx,hpc,hz,rfl⟩ := ha
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨hs,hd⟩,hm⟩ := ht
  have hj : p.natDegree < a.dy+1 := Nat.lt_succ_of_le hp
  have hi (j : ℕ) : (p.coeff j).natDegree < stride := lt_of_le_of_lt (hpx j) hs
  have hs' : 0 < stride := Nat.zero_lt_of_lt hs
  have hD : stride*(a.dy+1)-1+1 = stride*(a.dy+1) :=
    Nat.sub_add_cancel (Nat.mul_pos hs' (Nat.succ_pos a.dy))
  have hz' : a.z = ∑ k ∈ range (stride*(a.dy+1)-1+1), digit p stride k * (base b:ℤ)^k := by
    rw [hD, hz, flatten hj hi]
  have hcoeff := PackedSign.nonneg (fun k _ => (hpc (k/stride) (k%stride)).trans_lt hd) hz' hm
  rw [eval₂_eq_sum_range' _ hj]
  refine sum_nonneg fun j hj' => mul_nonneg ?_ (pow_nonneg hy _)
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (hi j)]
  refine sum_nonneg fun i hi' => mul_nonneg ?_ (pow_nonneg hx _)
  have hi'' := mem_range.mp hi'
  have ht' : stride*j + i < stride*(a.dy+1) := by
    have hm' := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt (mem_range.mp hj'))
    rw [Nat.mul_succ] at hm'
    omega
  have hp' := hcoeff (stride*j+i) (by omega)
  change 0 ≤ digit p stride (stride*j+i) at hp'
  rw [digit_at _ _ _ _ hi''] at hp'
  exact Int.cast_nonneg hp'

end ThresholdHC.Universal.PackedGrid
