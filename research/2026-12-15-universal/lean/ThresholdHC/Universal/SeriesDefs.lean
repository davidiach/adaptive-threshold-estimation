import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Scaled series for large caps

The variables t and y stand for 1/N and N d² respectively. The sign
of the alternating series is included in A.
-/

noncomputable section
namespace ThresholdHC.Universal.Series
open Finset

def I (t : ℝ) (i : ℕ) := 1-(i:ℝ)*t
def D (t : ℝ) (i : ℕ) := 1-((i:ℝ)+1/2)*t

def A (t y : ℝ) (j : ℕ) :=
  (-y)^j / (j.factorial:ℝ) * (∏ i ∈ range (2*j), I t i) / (∏ i ∈ range j, D t i)

def Cterm (t y : ℝ) (j : ℕ) := 2*I t (2*j)*A t y j/(2*j+1:ℝ)
def Jterm (t y : ℝ) (j : ℕ) :=
  (2*j+1+(2*j-1)*t:ℝ)/(2*j+3:ℝ)*Cterm t y j
def Gterm (t y : ℝ) (j : ℕ) := A t y j
def Fterm (t y : ℝ) (j : ℕ) := I t (2*j)*A t y j/D t j
def Hterm (t y : ℝ) (j : ℕ) := (1/2-(j:ℝ))*A t y j/D t j

end ThresholdHC.Universal.Series
end
