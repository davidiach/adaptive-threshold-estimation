import ThresholdHC.Universal.GridBasis

/-!
# Balanced product tree for homogeneous sums

For a term at j, the product uses the left factors at all indices
below j and the right factors at all indices above j. A block stores
its left product, right product and weighted sum. Concatenation uses
only those three entries. Index zero never occurs in the right factors
of a weighted term, so its special right factor supplies the common
denominator as an additional result of the same calculation.
-/
namespace ThresholdHC.Universal.Series.Grid.Fast
open Finset PackedGrid

structure Block where
  left : Code
  right : Code
  value : Code

def join (a b : Block) : Block :=
  ⟨a.left*b.left, a.right*b.right, a.value*b.right + a.left*b.value⟩

def tree (f : ℕ → Block) : ℕ → ℕ → ℕ → Block
  | 0, a, n => if n = 0 then ⟨lit 1,lit 1,lit 0⟩ else f a
  | d+1, a, n =>
    let k := n/2
    if n = 1 then f a else join (tree f d a k) (tree f d (a+k) (n-k))

def leaf (P y X B : Code) (term : ℕ → Code) (j : ℕ) : Block :=
  let L := ipC P y (2*j)*ipC P y (2*j+1)*(X*X)
  let R := if j = 0 then (P*P)*(P*dpC P y 0)*B else P*dpC P y j*(B*B)
  ⟨L, R, term j⟩

def fold (P y X B : Code) (term : ℕ → Code) := tree (leaf P y X B term) 6 0 36

def factor (P y : Code) (low : Bool) := if low then lit 3*P-y else lit 3*P

end ThresholdHC.Universal.Series.Grid.Fast
