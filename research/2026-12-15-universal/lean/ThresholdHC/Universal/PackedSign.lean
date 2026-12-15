import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Simultaneous coefficient sign checks

A base-B digit has b data bits and one sign bit. Adding the mask moves
each signed coefficient into [0,B) without a carry to the next digit.
A single bitwise AND can then test all D+1 signs. Only the integer
evaluation and the bit test need kernel reduction for each witness.
-/
namespace ThresholdHC.Universal.PackedSign
open Finset Polynomial

def base (b : ℕ) := 2^(b+1)

def mask (b D : ℕ) := 2^b * ((base b ^ (D+1)-1)/(base b-1))

private def pack (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * base b ^ i

private theorem base_gt (b : ℕ) : 2^b < base b := by
  rw [base, pow_succ]
  have h : 0 < (2:ℕ)^b := by positivity
  omega

private theorem mask_eq (b D : ℕ) : mask b D = pack b (D+1) (fun _ => 2^b) := by
  have h : 0 < (2:ℕ)^b := by positivity
  have hb : 2 ≤ base b := by have := base_gt b; omega
  rw [mask, ← Nat.geomSum_eq hb, mul_sum, pack]

private theorem pack_succ (b n : ℕ) (f : ℕ → ℕ) :
    pack b (n+1) f = f 0 + base b * pack b n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  rw [pow_succ', mul_left_comm]

private theorem unpack {b n : ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < n, f i < base b)
    (hm : pack b n f &&& pack b n (fun _ => 2^b) = pack b n (fun _ => 2^b)) :
    ∀ i < n, 2^b ≤ f i := by
  have hb := base_gt b
  have hpos : 0 < base b := Nat.zero_lt_of_lt hb
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pack_succ, pack_succ] at hm
    have hf' := hf 0 (Nat.succ_pos _)
    intro i hi
    cases i with
    | zero =>
      have h := congrArg (fun x => x % base b) hm
      change (_ &&& _) % 2^(b+1) = _ % base b at h
      rw [Nat.and_mod_two_pow] at h
      simp only [show 2^(b+1) = base b from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
        Nat.mod_eq_of_lt hf'] at h
      exact h ▸ Nat.and_le_left
    | succ i =>
      have h := congrArg (fun x => x / base b) hm
      change (_ &&& _) / 2^(b+1) = _ / base b at h
      rw [Nat.and_div_two_pow] at h
      simp only [show 2^(b+1) = base b from rfl, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hb,
        Nat.div_eq_of_lt hf', zero_add] at h
      exact ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) h i (by omega)

/-- A signed evaluation and one mask test certify all coefficient signs. -/
theorem nonneg {b D : ℕ} {A : ℕ → ℤ} {Z : ℤ}
    (ha : ∀ i ≤ D, |A i| < (2:ℤ)^b)
    (hz : Z = ∑ i ∈ range (D+1), A i * (base b:ℤ)^i)
    (hm : ((Z+mask b D).toNat &&& mask b D) = mask b D) :
    ∀ i ≤ D, 0 ≤ A i := by
  let f (i : ℕ) : ℕ := (A i + (2:ℤ)^b).toNat
  have hf (i : ℕ) (hi : i < D+1) : f i < base b ∧ (f i:ℤ) = A i + (2:ℤ)^b := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (ha i (by omega))
    have hh : (base b:ℤ) = (2:ℤ)^b * 2 := by rw [base, pow_succ]; push_cast; rfl
    unfold f
    omega
  have hsum : Z + (mask b D : ℤ) = (pack b (D+1) f : ℤ) := by
    rw [hz, mask_eq, pack, pack]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [(hf i (mem_range.mp hi)).2, add_mul]
  rw [hsum, Int.toNat_natCast, mask_eq] at hm
  intro i hi
  have hi' : i < D+1 := by omega
  have h := unpack (fun j hj => (hf j hj).1) hm i hi'
  have hc : (2:ℤ)^b ≤ (f i:ℤ) := by exact_mod_cast h
  rw [(hf i hi').2] at hc
  omega

/-- Nonnegative coefficients give a nonnegative real polynomial on the
entire nonnegative axis. The degree bound may be strict. -/
theorem polynomial_nonneg {b D : ℕ} {p : ℤ[X]} {Z : ℤ}
    (hdeg : p.natDegree ≤ D) (ha : ∀ i ≤ D, |p.coeff i| < (2:ℤ)^b)
    (hz : Z = p.eval (base b:ℤ))
    (hm : ((Z+mask b D).toNat &&& mask b D) = mask b D)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p.eval₂ (Int.castRingHom ℝ) x := by
  have hd : p.natDegree < D+1 := Nat.lt_succ_of_le hdeg
  rw [eval_eq_sum_range' hd] at hz
  have hp := nonneg ha hz hm
  rw [eval₂_eq_sum_range' _ hd]
  refine sum_nonneg fun i hi => mul_nonneg ?_ (pow_nonneg hx _)
  exact Int.cast_nonneg (hp i (Nat.le_of_lt_succ (mem_range.mp hi)))

end ThresholdHC.Universal.PackedSign
