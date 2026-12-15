import ThresholdHC.SharpConstants.FiveRootIntervals
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Secant enclosures for a map on a square

The two coefficients of a secant need only exist for each pair of input
points. Their interval enclosures compose algebraically, with no numerical
differentiation or chain-rule estimates. A failed positivity check makes
the entire enclosing packet invalid.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed.Enclosure

abbrev Point := ℝ × ℝ

set_option genSizeOf false in
structure Packet (p : Point) (s : Set Point) where
  f : Point → ℝ
  v : Box
  center : Box
  dx : Box
  dy : Box
  ok : Bool
  sound : ok = true →
    center.Holds (f p) ∧ (∀ x ∈ s, v.Holds (f x)) ∧
      ∀ x ∈ s, ∀ y ∈ s, ∃ a b : ℝ, dx.Holds a ∧ dy.Holds b ∧
        f x - f y = a*(x.1 - y.1) + b*(x.2 - y.2)

variable {p : Point} {s : Set Point}

def Packet.fixed (x : ℝ) (i : Box) (h : i.Holds x) : Packet p s where
  f _ := x
  v := i
  center := i
  dx := Box.int 0
  dy := Box.int 0
  ok := true
  sound _ := by
    refine ⟨h,fun _ _ => h,fun _ _ _ _ => ⟨_,_,Box.Holds.int 0,Box.Holds.int 0,?_⟩⟩
    simp

def Packet.int (n : ℤ) : Packet p s := Packet.fixed n _ (Box.Holds.int n)

def Packet.neg (A : Packet p s) : Packet p s where
  f x := -A.f x
  v := A.v.neg
  center := A.center.neg
  dx := A.dx.neg
  dy := A.dy.neg
  ok := A.ok
  sound h := by
    obtain ⟨hp,hv,hd⟩ := A.sound h
    refine ⟨hp.neg,fun x hx => (hv x hx).neg,?_⟩
    intro x hx y hy
    obtain ⟨a,b,ha,hb,e⟩ := hd x hx y hy
    refine ⟨_,_,ha.neg,hb.neg,?_⟩
    linarith only [e]

def Packet.add (A B : Packet p s) : Packet p s where
  f x := A.f x + B.f x
  v := A.v.add B.v
  center := A.center.add B.center
  dx := A.dx.add B.dx
  dy := A.dy.add B.dy
  ok := A.ok && B.ok
  sound h := by
    obtain ⟨hp,hv,hd⟩ := A.sound (Bool.and_eq_true_iff.mp h).1
    obtain ⟨hp',hv',hd'⟩ := B.sound (Bool.and_eq_true_iff.mp h).2
    refine ⟨hp.add hp',fun x hx => (hv x hx).add (hv' x hx),?_⟩
    intro x hx y hy
    obtain ⟨a,b,ha,hb,e⟩ := hd x hx y hy
    obtain ⟨c,d,hc,hd',e'⟩ := hd' x hx y hy
    refine ⟨_,_,ha.add hc,hb.add hd',?_⟩
    linarith only [e,e']

def Packet.sub (A B : Packet p s) : Packet p s := A.add B.neg

def Packet.mul (A B : Packet p s) : Packet p s where
  f x := A.f x * B.f x
  v := A.v.mul B.v
  center := A.center.mul B.center
  dx := (A.dx.mul B.v).add (A.v.mul B.dx)
  dy := (A.dy.mul B.v).add (A.v.mul B.dy)
  ok := A.ok && B.ok
  sound h := by
    obtain ⟨hp,hv,hd⟩ := A.sound (Bool.and_eq_true_iff.mp h).1
    obtain ⟨hp',hv',hd'⟩ := B.sound (Bool.and_eq_true_iff.mp h).2
    refine ⟨hp.mul hp',fun x hx => (hv x hx).mul (hv' x hx),?_⟩
    intro x hx y hy
    obtain ⟨a,b,ha,hb,e⟩ := hd x hx y hy
    obtain ⟨c,d,hc,hd',e'⟩ := hd' x hx y hy
    refine ⟨_,_,(ha.mul (hv' x hx)).add ((hv y hy).mul hc),
      (hb.mul (hv' x hx)).add ((hv y hy).mul hd'),?_⟩
    linarith only [congrArg (fun t => t * B.f x) e,congrArg (fun t => A.f y * t) e']

def Packet.sq (A : Packet p s) : Packet p s := A.mul A

def Packet.inv (A : Packet p s) : Packet p s where
  f x := (A.f x)⁻¹
  v := A.v.inv
  center := A.center.inv
  dx := (A.dx.neg.mul A.v.inv).mul A.v.inv
  dy := (A.dy.neg.mul A.v.inv).mul A.v.inv
  ok := A.ok && decide (0 < A.v.lo ∧ 0 < A.center.lo)
  sound h := by
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₃,h₄⟩ := of_decide_eq_true h₂
    obtain ⟨hp,hv,hd⟩ := A.sound h₁
    refine ⟨hp.inv h₄,fun x hx => (hv x hx).inv h₃,?_⟩
    intro x hx y hy
    obtain ⟨a,b,ha,hb,e⟩ := hd x hx y hy
    have X := (hv x hx).inv h₃
    have Y := (hv y hy).inv h₃
    refine ⟨_,_,(ha.neg.mul X).mul Y,(hb.neg.mul X).mul Y,?_⟩
    have pos (t : Point) (ht : t ∈ s) : 0 < A.f t := by
      have hh : (0:ℝ) < A.v.lo := by exact_mod_cast h₃
      exact pos_of_mul_pos_left (hh.trans_le (hv t ht).1) scale_pos.le
    have hX := pos x hx
    have hY := pos y hy
    field_simp
    linarith only [e]

def Packet.div (A B : Packet p s) : Packet p s := A.mul B.inv

end ThresholdHC.SharpConstants.Five.Fixed.Enclosure
end
