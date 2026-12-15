import ThresholdHC.Universal.GridFast
import ThresholdHC.Universal.GridCodes

/-!
# Balanced evaluation of both homogeneous tests
-/

namespace ThresholdHC.Universal.Series.Grid
open PackedGrid Fast

def biasLeaf (P y X : Code) (hi low last : Bool) (j : ℕ) :=
  let c := fun i => signedC (scale hi low j i)
  if j < count last then X * ipC P y (2*j) * P * (c 0 * dpC P y j + c 1 * P)
  else lit 0

def widthLeaf (P y B : Code) (hi low : Bool) (j : ℕ) :=
  let c := fun i => signedC (scale hi low j i)
  let i := ipC P y (2*j)
  let d := dpC P y j
  B * ((if j < 35 then d*i*(c 2*P+c 3*(lit 2*y)) else lit 0) +
    (c 4*d+c 5*i+c 6*P)*(P*P))

def checkFast (l h q : ℕ) (hi low last : Bool) : Bool :=
  let x := input bits
  let y := inputY bits stride
  let P := lit 144*(lit 1+y)
  let X := lit l + lit h*x
  let B := lit q * (lit 1+x)
  let R := fold P y X B (biasLeaf P y X hi low last)
  let S := lit C * (lit 3 * R.right)
  let F := S + factor P y low * R.value
  let V := factor P y low * (fold P y X B (widthLeaf P y B hi low)).value
  both (pnum hi) X B S F V

end ThresholdHC.Universal.Series.Grid
