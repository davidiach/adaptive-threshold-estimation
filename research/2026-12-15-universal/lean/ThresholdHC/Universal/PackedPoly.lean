import ThresholdHC.Universal.PackedSign
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NormNum

/-!
# Arithmetic for simultaneous polynomial sign tests

A code carries an integer evaluation, an upper bound on the degree,
and an upper bound on the absolute value of every coefficient. Each
operation preserves a polynomial witness explaining all three fields.
-/
namespace ThresholdHC.Universal.PackedPoly
open Finset Polynomial PackedSign

structure Code where
  z : ℤ
  deg : ℕ
  h : ℤ

instance : Add Code := ⟨fun a b => ⟨a.z+b.z, max a.deg b.deg, a.h+b.h⟩⟩
instance : Sub Code := ⟨fun a b => ⟨a.z-b.z, max a.deg b.deg, a.h+b.h⟩⟩
instance : Mul Code := ⟨fun a b =>
  ⟨a.z*b.z, a.deg+b.deg, ((min a.deg b.deg : ℕ) + 1:ℤ)*a.h*b.h⟩⟩

def lit (i : ℕ) : Code := ⟨i,0,i⟩

def input (b : ℕ) : Code := ⟨base b,1,1⟩

def test (b : ℕ) (a : Code) : Bool :=
  decide (a.h < (2:ℤ)^b) &&
  decide (((a.z + mask b a.deg).toNat &&& mask b a.deg) = mask b a.deg)

def Rep (b : ℕ) (x : ℝ) (a : Code) (v : ℝ) : Prop :=
  ∃ p : ℤ[X], p.natDegree ≤ a.deg ∧ (∀ i, |p.coeff i| ≤ a.h) ∧
    a.z = p.eval (base b : ℤ) ∧ v = p.eval₂ (Int.castRingHom ℝ) x

theorem rep_lit (b : ℕ) (x : ℝ) (i : ℕ) : Rep b x (lit i) (i:ℝ) := by
  refine ⟨C (i:ℤ), by simp [lit], ?_, by simp [lit], by simp⟩
  intro j
  rw [coeff_C]
  split <;> simp [lit]

theorem rep_input (b : ℕ) (x : ℝ) : Rep b x (input b) x := by
  refine ⟨X, by simp [input], ?_, by simp [input], by simp⟩
  intro j
  rw [coeff_X]
  split <;> simp [input]

variable {b : ℕ} {x v w : ℝ} {a d : Code}

theorem Rep.add (ha : Rep b x a v) (hd : Rep b x d w) : Rep b x (a+d) (v+w) := by
  obtain ⟨p,hp,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqc,ht,rfl⟩ := hd
  refine ⟨p+q, natDegree_add_le_of_le hp hq, ?_, ?_, by rw [eval₂_add]⟩
  · intro j
    rw [coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hpc j) (hqc j))
  · rw [eval_add, ← hz, ← ht]
    rfl

theorem Rep.sub (ha : Rep b x a v) (hd : Rep b x d w) : Rep b x (a-d) (v-w) := by
  obtain ⟨p,hp,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqc,ht,rfl⟩ := hd
  refine ⟨p-q, natDegree_sub_le_of_le hp hq, ?_, ?_, by rw [eval₂_sub]⟩
  · intro j
    rw [coeff_sub]
    exact (abs_sub _ _).trans (add_le_add (hpc j) (hqc j))
  · rw [eval_sub, ← hz, ← ht]
    rfl

private theorem mul_height {p q : ℤ[X]} {A B : ℤ} {D : ℕ}
    (hp : p.natDegree ≤ D) (hpc : ∀ i, |p.coeff i| ≤ A)
    (hqc : ∀ i, |q.coeff i| ≤ B) (j : ℕ) :
    |(p*q).coeff j| ≤ ((D:ℤ)+1)*A*B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hA := (abs_nonneg _).trans (hpc 0)
  have hB := (abs_nonneg _).trans (hqc 0)
  let f (i : ℕ) := p.coeff i * q.coeff (j-i)
  have htr : ∑ i ∈ range (j+1), f i = ∑ i ∈ range (min j D+1), f i := by
    refine (sum_subset (range_mono (by omega)) ?_).symm
    intro i hi h
    simp only [mem_range] at hi h
    simp [f, coeff_eq_zero_of_natDegree_lt (p := p) (show p.natDegree < i by omega)]
  change |∑ i ∈ range (j+1), f i| ≤ _
  rw [htr]
  calc
    _ ≤ ∑ i ∈ range (min j D+1), |f i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (min j D+1), A*B := by
      refine sum_le_sum fun i _ => ?_
      rw [show f i = _ from rfl, abs_mul]
      exact mul_le_mul (hpc i) (hqc _) (abs_nonneg _) hA
    _ ≤ ((D:ℤ)+1)*A*B := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_assoc ((D:ℤ)+1)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (min_le_right j D))
        (mul_nonneg hA hB)

theorem Rep.mul (ha : Rep b x a v) (hd : Rep b x d w) : Rep b x (a*d) (v*w) := by
  obtain ⟨p,hp,hpc,hz,rfl⟩ := ha
  obtain ⟨q,hq,hqc,ht,rfl⟩ := hd
  refine ⟨p*q, natDegree_mul_le_of_le hp hq, ?_, ?_, by rw [eval₂_mul]⟩
  · intro j
    change |(p*q).coeff j| ≤ ((min a.deg d.deg : ℕ)+1:ℤ)*a.h*d.h
    rcases le_total a.deg d.deg with h|h
    · rw [min_eq_left h]
      exact mul_height hp hpc hqc j
    · rw [min_eq_right h, mul_comm p q, mul_right_comm _ a.h]
      exact mul_height hq hqc hpc j
  · rw [eval_mul, ← hz, ← ht]
    rfl

theorem Rep.nonneg (ha : Rep b x a v) (ht : test b a = true) (hx : 0 ≤ x) : 0 ≤ v := by
  obtain ⟨p,hp,hpc,hz,rfl⟩ := ha
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact polynomial_nonneg hp (fun i _ => (hpc i).trans_lt ht.1) hz ht.2 hx

end ThresholdHC.Universal.PackedPoly
