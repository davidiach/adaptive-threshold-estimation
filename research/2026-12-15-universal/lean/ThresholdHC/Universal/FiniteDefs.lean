import Mathlib.Basic.Real.Basic

/-!
# Integer tests for a single finite cap

The two coordinates d and 1 are represented by Z and 2D.
The arguments h,c,j,g,q encode a common positive scale h times the
constant one, mean, age sum, and survival at N and N-1 respectively.
-/

namespace ThresholdHC.Universal.Finite

def margins {α : Type} [Mul α] [Add α] [Sub α] (lit : ℕ → α)
    (m N : ℕ) (D Z h c j g q : α) : α × α :=
  let sq := fun u : α => u*u
  let P := lit (m+1)
  let n := lit N
  let a := lit 120 * P - lit 1855 * n
  let R := P - lit 3*n
  let L := lit 3000 * (P - lit 2*n)
  let T := L + lit 1009*n + lit 2000
  let S := lit 43200000000 * L * R
  let A := a * (lit 2000*n + a) * (q-g)
  let V := lit 1000000 * (lit 3*c - lit 4*n*g) + A
  let U := lit 1000000 * (lit 4*c + lit 9*j - sq n * (lit 4*g + q)) + n*A
  let W := lit 5832000000 * L * R * c + lit 5000 * (T*R*V + L*U)
  let F := lit 4000 * D*h - Z * (lit 2000*c + a*q)
  let Y := P * sq (S*F) + lit 4 * sq (lit 4000*D*W)
  let E := sq (lit 1011 * (lit 2*S*D*h))
  (lit 4 * P * E - Y, lit 16 * sq D * E - sq Z * Y)

end ThresholdHC.Universal.Finite
