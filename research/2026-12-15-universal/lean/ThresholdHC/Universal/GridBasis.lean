import ThresholdHC.Universal.GridPref
import ThresholdHC.Universal.PackedGrid

/-!
# Packed linear factors of the homogeneous basis
-/
namespace ThresholdHC.Universal.Series.Grid
open PackedGrid

def ipC (P y : Code) (i : ℕ) := P - lit (2*i) * y

def dpC (P y : Code) (i : ℕ) := P - lit (2*i+1) * y

variable {b stride : ℕ} {x y P V : ℝ} {p v : Code}

theorem rep_ip (hp : Rep b stride x y p P) (hy : Rep b stride x y v V) (i : ℕ) :
    Rep b stride x y (ipC p v i) (ip P V i) := by
  simpa only [ipC, ip, Nat.cast_mul, Nat.cast_ofNat] using
    hp.sub ((rep_lit b stride x y (2*i)).mul hy)

theorem rep_dp (hp : Rep b stride x y p P) (hy : Rep b stride x y v V) (i : ℕ) :
    Rep b stride x y (dpC p v i) (dp P V i) := by
  simpa only [dpC, dp, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    hp.sub ((rep_lit b stride x y (2*i+1)).mul hy)

end ThresholdHC.Universal.Series.Grid
