import ThresholdHC.Universal.SeriesRectangle
import ThresholdHC.Universal.GridPref

noncomputable section
namespace ThresholdHC.Universal.Series.Grid

def Hval (low : Bool) : ℝ := if low then 0.56418 else 0.5642
def kval (hi : Bool) : ℝ := if hi then 145/9 else 143/9

def coeff (k H : ℝ) (j : ℕ) (i : ℕ) : ℝ :=
  let L := 0.27/2+3*1.025/(32*0.27)
  let T := 4*0.078/(32*0.27)
  let U := 9*0.078/(32*0.27)
  let V := 4*(1.025+0.078)/(32*0.27)
  let F := 0.078/(32*0.27)
  let W := (1.025+0.078)/(32*0.27)
  let a := correction k
  let s := H*(-9)^j / (j.factorial:ℝ)
  let c := s * (2/(2*j+1:ℝ))
  match i with
  | 0 => -3*c
  | 1 => -3*s*a/2
  | 2 => c * (L+U*(2*j+1)/(2*j+3))
  | 3 => c * (T+U*(2*j-1)/(2*j+3))
  | 4 => -s * V
  | 5 => -s * F
  | _ => s * W * a * (2+a) * ((1-2*j)/2)

def biasTerm (P y X B k : ℝ) (low : Bool) (j : ℕ) :=
  let c := coeff k (Hval low) j
  pref P y X B low j * X * ip P y (2*j) * P * (c 0 * dp P y j + c 1 * P)

def widthTerm (P y X B k : ℝ) (low : Bool) (j : ℕ) :=
  let c := coeff k (Hval low) j
  let i := ip P y (2*j)
  let d := dp P y j
  pref P y X B low j * B * (
    (if j < 35 then d*i*(c 2*P+c 3*(2*y)) else 0) +
    (c 4*d+c 5*i+c 6*P)*P^2)

end ThresholdHC.Universal.Series.Grid
end
