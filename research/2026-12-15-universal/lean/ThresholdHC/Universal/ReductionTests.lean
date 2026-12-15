import ThresholdHC.Universal.Reduction
import ThresholdHC.Universal.BalanceCall

/-!
# Scalar tests for capped balance walks

All quantities here are given by finite expressions as functions of
budget m, cap N and absolute gap d. No probability law is involved.
The parameter k in AGE.md equals (m+1)/N.
-/

noncomputable section
namespace ThresholdHC.Universal.Reduction
open Moments

/-- Cap used for integer budget m, when m ≥ 51. -/
def depth (m : ℕ) := (m+9)/16
def ratio (m N : ℕ) := (m+1:ℝ) / N
def adjust (m N : ℕ) := 0.065 + 0.12 * (ratio m N-16)
def basic (m N : ℕ) := 1 + (((1+2/(N:ℝ))/3+0.003)/(ratio m N-2))
def extra (m N : ℕ) := 1 / (ratio m N-3)

def bias (N : ℕ) (d a : ℝ) :=
  1-d*(cost (2*d) N + a*N*g (2*d) (N-1)/2)

def second (N : ℕ) (d a : ℝ) :=
  (3*cost (2*d) N - 4*N*g (2*d) N + bonus (2*d) a N)/16

def weighted (N : ℕ) (d a : ℝ) :=
  (4*cost (2*d) N + 9*age (2*d) N -
    (N:ℝ)^2*(4*g (2*d) N + g (2*d) (N-1)) + N*bonus (2*d) a N)/16/N

def width (m N : ℕ) (d : ℝ) :=
  proxy 0.27 (cost (2*d) N) (basic m N * second N d (adjust m N) +
    extra m N * weighted N d (adjust m N))

def loss (m N : ℕ) (d : ℝ) :=
  bias N d (adjust m N) ^ 2 / 4 + width m N d ^ 2 / (m+1:ℝ)

/-- The two inequalities in (5). -/
def Tests (m N : ℕ) (d : ℝ) : Prop :=
  loss m N d ≤ 0.5055^2 ∧ ((m:ℝ)+1)*d^2*loss m N d ≤ 0.5055^2

theorem depth_bounds {m : ℕ} (hm : 51 ≤ m) :
    3 ≤ depth m ∧ 14 * depth m ≤ m+1 ∧
    16 * depth m ≤ m+9 ∧ m+1 ≤ 16 * depth m + 7 := by
  unfold depth
  omega

end ThresholdHC.Universal.Reduction
end
