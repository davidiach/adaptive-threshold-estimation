import ThresholdHC.Universal.FiniteDefs
import ThresholdHC.Universal.PackedPoly
import ThresholdHC.Universal.ReductionTests

/-!
# Small-cap scalar comparisons on rational intervals

At z = 2d = Z/D we scale the survivor recurrence at index n by
(2D)^n n!. All operations are then integral. Two degree-bounded
polynomial tests give both comparisons on the entire interval.
-/
namespace ThresholdHC.Universal.Finite
open PackedPoly Moments

structure Row where
  h : Code
  c : Code
  j : Code
  g : Code
  prev : Code

def rows (D Z : Code) : ℕ → Row
  | 0 => ⟨lit 1,lit 0,lit 0,lit 1,lit 1⟩
  | n+1 =>
    let a := rows D Z n
    let l := lit 2 * D * lit (n+1)
    let z := lit n * Z
    ⟨l * a.h, l * (a.c+a.g), l * (a.j+lit n * a.g),
      lit (2*n+1) * D * a.g - z*z*a.prev, a.g⟩

def compute (m N : ℕ) (D Z : Code) : Code × Code :=
  let a := rows D Z N
  margins lit m N D Z a.h a.c a.j a.g (lit 2 * D * lit N * a.prev)

def bits (n : ℕ) := 28*n+300

def check (m N l u : ℕ) : Bool :=
  let b := bits N
  let X := input b
  let D := lit 4 * (lit 1+X)
  let Z := lit l + lit u*X
  let v := compute m N D Z
  test b v.1 && test b v.2

def pass (m N : ℕ) := check m N 0 1 && check m N 1 2 && check m N 2 3 && check m N 3 4

end ThresholdHC.Universal.Finite
