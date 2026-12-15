import ThresholdHC.Universal.SeriesDefs
import Mathlib.Order.Interval.Set.Basic

/-!
# The finite-degree comparisons on a fixed rectangle

The parameter t is the reciprocal cap, u is the scaled absolute gap,
k is the ratio of budget plus one to cap, and h is the scaled fair
survival mass. A truncation index n means n summands, starting at zero.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

def correction (k : ℝ) : ℝ := 0.065 + 0.12*(k-16)

def signed (u k h C F : ℝ) : ℝ :=
  1-u*h*(C+correction k*F/2)

def spread (t k C J G F H : ℝ) : ℝ :=
  (0.27/2+3*1.025/(32*0.27)+4*0.078*t/(32*0.27))*C +
  9*0.078/(32*0.27)*J - 4*(1.025+0.078)/(32*0.27)*G -
  0.078/(32*0.27)*F +
  (1.025+0.078)/(32*0.27)*(correction k*(2+correction k))*H

def truncatedBias (t u k h : ℝ) (n : ℕ) :=
  signed u k h (∑ j ∈ range n, Cterm t (u^2) j) (∑ j ∈ range n, Fterm t (u^2) j)

def truncatedWidth (t u k h : ℝ) :=
  h * spread t k
    (∑ j ∈ range 35, Cterm t (u^2) j)
    (∑ j ∈ range 35, Jterm t (u^2) j)
    (∑ j ∈ range 36, Gterm t (u^2) j)
    (∑ j ∈ range 36, Fterm t (u^2) j)
    (∑ j ∈ range 36, Hterm t (u^2) j)

/-- The tangent minorant comparisons in (6). -/
def Safe (u k x y : ℝ) : Prop :=
  x^2/4 + y^2/k ≤ 0.5055^2 ∧
  u^2*(x^2/4 + y^2/k) ≤ 0.5055^2*(32-k)/256

/-- Two continuous coordinates remain after interpolation. Only 8 choices of
(k,h,n) need to be considered at any point in this rectangle. -/
def Rectangle : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) (1/72), ∀ u ∈ Set.Icc (0:ℝ) 3,
  ∀ k : ℝ, k = 16-1/9 ∨ k = 16+1/9 →
  ∀ h : ℝ, h = 0.56418*(1-t/6) ∨ h = 0.5642 →
  ∀ n : ℕ, n = 35 ∨ n = 36 →
  Safe u k (truncatedBias t u k h n) (truncatedWidth t u k h)

end ThresholdHC.Universal.Series
end
