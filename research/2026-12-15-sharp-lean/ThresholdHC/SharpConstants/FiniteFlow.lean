import ThresholdHC.SharpConstants.ResidualData

/-!
# Integer verification of the short heat rows

The two low decimal digits of each row record the last strictly positive
parent. Further blocks contain scores in increasing lattice order, rounded
down after every averaging operation at scale 10^24. The test only uses
integer arithmetic. Soundness is proved separately over the reals.
-/
namespace ThresholdHC.SharpConstants.FlowCheck
open Residual

def scale : ℕ := 10^24

def readScore (u s : ℕ) : ℕ := (u/100 / 10^(27*(s/2))) % 10^27

def center (k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun i a => 2 * (2*i+1) * a / (i+1)) k

def fract (m r k : Nat) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (if r=0 then (0,1) else (1,m+1))
   (fun j p => let s := 2*j+r
               (2*p.2 + (m-s)*p.1, (m+s+2)*p.2)) k

def frac (m s : Nat) : ℕ × ℕ := fract m (s%2) (s/2)

-- Weights of the positive inner parent, positive outer and negative outer.
def left (n s : ℕ) : ℕ :=
  let p := frac (n+1) s
  (p.2-s*p.1)*(n+1+s+2)

def right (n s : ℕ) : ℕ :=
  let p := frac (n+1) (s+2)
  p.2-(s+2)*p.1

def debt (n s : ℕ) : ℕ :=
  let p := frac (n+1) (s+2)
  (s+2)*p.1-p.2

def den (n s : ℕ) : ℕ := (n+1)*(frac (n+1) (s+2)).2

def mix (n u v j : ℕ) : Bool :=
  let s := 2*j+n%2
  decide (readScore v (s+1) =
    (left n s * readScore u s + right n s * readScore u (s+2)) /
      (left n s + right n s))

def checkAll (f : ℕ → Bool) (k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun j t => f (j+1) && t) k

def checkRow (n u v : ℕ) : Bool :=
  let s := u % 100
  decide (s ≤ n) && decide (s % 2 = n % 2) &&
    decide (0 < left n s) && decide (0 < debt n s) &&
    (if n % 2 = 0 then decide (readScore u 0 = (n+1)*center (n/2)*scale / 2^n) else true) &&
    (if n < 1023 then checkAll (mix n u v) (s/2) else true)

def shortTest (n u : ℕ) : Bool :=
  let s := u % 100
  let z := readScore u s
  let e := min (left n s) (debt n s)
  let d := den n s
  let a := (rows n).2.1
  let b := (rows n).2.2
  decide ((rows n).1 = s) &&
  decide ((e : ℤ)*10^18*(125*((z:ℤ)+n)^2 - 44*((n:ℤ)+1)*scale^2) ≤ 1000*(d:ℤ)*scale^2*a) &&
  decide ((e : ℤ)*10^18*(127*((s:ℤ)+1)*scale - 300*(z:ℤ)) ≤ 1250*(d:ℤ)*scale*b)

def lateTest (n u : ℕ) : Bool :=
  let s := u % 100
  let z := readScore u s
  decide (125*(z+n)^2 ≤ 44*(n+1)*scale^2) && decide (127*(s+1)*scale ≤ 300*z)

def baseTest (u j : ℕ) : Bool :=
  let s := 2*j+1
  let z := readScore u s
  decide (((794000*32^6 + 401000*s^2*32^4 + 155975*s^4*32^2 + 7446*s^6)*scale) ≤
    z*1000000*32^5 + (449653*s*32^5 + 274845*s^3*32^3 + 52355*s^5*32)*scale) &&
  decide ((z+1023)*1000000*32^5 + (439695*s*32^5 + 274461*s^3*32^3 + 73177*s^5*32)*scale ≤
    (802000*32^6 + 393436*s^2*32^4 + 173857*s^4*32^2 + 15043*s^6)*scale)

def test (n u v : ℕ) : Bool :=
  checkRow n u v && (if n < 400 then shortTest n u else lateTest n u) &&
  (if n = 1023 then checkAll (baseTest u) ((u%100)/2) else true)

end ThresholdHC.SharpConstants.FlowCheck
