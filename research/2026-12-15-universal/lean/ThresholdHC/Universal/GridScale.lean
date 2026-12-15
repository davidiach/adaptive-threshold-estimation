import ThresholdHC.Universal.GridDefs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Exact integer coefficients for the packed grid
-/
namespace ThresholdHC.Universal.Series.Grid

def C : ℕ := 258416644046865329874856146855916281968279269933056000000000000000000

def numerator (hi low : Bool) (j i : ℕ) : ℤ :=
  let a : ℤ := if hi then 47 else 31
  let t : ℤ := (if low then 28209 else 28210) * (-9)^j
  let x := 2*(j:ℤ)+1
  let y := 2*(j:ℤ)+3
  (C:ℤ) * t * (match i with
    | 0 => -6
    | 1 => -3*a
    | 2 => 2*(7069*y+1170*x)
    | 3 => 2*(52*y+117*(2*(j:ℤ)-1))
    | 4 => -1103
    | 5 => -13
    | _ => 1103*a*(1200+a)*(1-2*(j:ℤ)))

def denominator (j i : ℕ) : ℤ :=
  let x := 2*(j:ℤ)+1
  let y := 2*(j:ℤ)+3
  50000 * (j.factorial:ℤ) * (match i with
    | 0 => x
    | 1 => 1200
    | 2 => 14400*x*y
    | 3 => 1440*x*y
    | 4 => 2160
    | 5 => 1440
    | _ => 8640*600*600*2)

def scale (hi low : Bool) (j i : ℕ) : ℤ :=
  numerator hi low j i / denominator j i

end ThresholdHC.Universal.Series.Grid
