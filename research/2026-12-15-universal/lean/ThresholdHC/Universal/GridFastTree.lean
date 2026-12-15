import ThresholdHC.Universal.GridFast

/-!
# Correctness of the product tree

A partial sum over [a,a+n) includes the left factors before a term
and the right factors after it, excluding either factor at the term.
-/
noncomputable section
namespace ThresholdHC.Universal.Series.Grid.Fast
open Finset PackedGrid

def seg (L : ℕ → ℝ) (a n : ℕ) := ∏ i ∈ range n, L (a+i)

def middle (L R F : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ i ∈ range n, seg L a i * seg R (a+i+1) (n-(i+1)) * F (a+i)

private theorem seg_add (L : ℕ → ℝ) (a n k : ℕ) :
    seg L a (n+k) = seg L a n * seg L (a+n) k := by
  unfold seg
  rw [prod_range_add]
  simp only [Nat.add_assoc]

private theorem middle_add (L R F : ℕ → ℝ) (a n k : ℕ) :
    middle L R F a (n+k) =
      middle L R F a n * seg R (a+n) k + seg L a n * middle L R F (a+n) k := by
  unfold middle
  rw [sum_range_add, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show n+k-(i+1)=n-(i+1)+k by omega, seg_add R, show a+i+1+(n-(i+1))=a+n by omega]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [seg_add L, show n+k-(n+i+1) = k-(i+1) by omega, ← Nat.add_assoc a n i]
    ring

variable {b stride : ℕ} {x y : ℝ}

def Models (b s : ℕ) (x y : ℝ) (u : Block) (L R F : ℕ → ℝ) (a n : ℕ) : Prop :=
  Rep b s x y u.left (seg L a n) ∧ Rep b s x y u.right (seg R a n) ∧
  Rep b s x y u.value (middle L R F a n)

theorem tree_models (f : ℕ → Block) (L R F : ℕ → ℝ) (d a n : ℕ) (hn : n ≤ 2^d)
    (hf : ∀ i, a ≤ i → i < a+n →
      Rep b stride x y (f i).left (L i) ∧ Rep b stride x y (f i).right (R i) ∧
      Rep b stride x y (f i).value (F i)) :
    Models b stride x y (tree f d a n) L R F a n := by
  induction d generalizing a n with
  | zero =>
    simp only [pow_zero] at hn
    rcases Nat.eq_zero_or_pos n with rfl|h
    · have h1 : Rep b stride x y (lit 1) 1 := by simpa using rep_lit b stride x y 1
      have h0 : Rep b stride x y (lit 0) 0 := by simpa using rep_lit b stride x y 0
      simpa [Models,tree,middle,seg] using And.intro h1 (And.intro h1 h0)
    · obtain rfl : n = 1 := by omega
      simpa [Models,tree,middle,seg] using hf a le_rfl (by omega)
  | succ d ih =>
    rw [tree]
    split
    next hn1 =>
      subst n
      simpa [Models,middle,seg] using hf a le_rfl (by omega)
    next =>
      rw [pow_succ] at hn
      let k := n/2
      have hk : k ≤ 2^d := by unfold k; omega
      have hk' : n-k ≤ 2^d := by unfold k; omega
      have hn' : k+(n-k) = n := by unfold k; omega
      obtain ⟨hl,hr,hv⟩ := ih a k hk (fun i ha hi => hf i ha (by omega))
      obtain ⟨hl',hr',hv'⟩ := ih (a+k) (n-k) hk' (fun i ha hi => hf i (by omega) (by omega))
      have ht : Models b stride x y (join (tree f d a k) (tree f d (a+k) (n-k)))
          L R F a (k+(n-k)) := by
        unfold Models
        rw [seg_add,seg_add,middle_add]
        exact ⟨hl.mul hl',hr.mul hr',(hv.mul hr').add (hl.mul hv')⟩
      rw [hn'] at ht
      exact ht

end ThresholdHC.Universal.Series.Grid.Fast
