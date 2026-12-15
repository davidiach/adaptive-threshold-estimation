import ThresholdHC.Revisits.AffinityProducts
import ThresholdHC.Revisits.RevisitLaw

/-!
# Four-atom likelihoods on a binary decision tree

The first branch adds a head to the chosen label and the second adds a tail.
The reflected law exchanges heads and tails in every likelihood factor.
-/

noncomputable section
namespace ThresholdHC.Revisits.Affinity
open Envelope

abbrev Counts := Fin 256 → ℕ

def expect (plus : Bool) (f : ℝ → ℝ) : Plan 256 → Counts → Counts → ℝ
  | .report z, a, b => (if plus then prob a b else prob b a) * f z
  | .flip i p q, a, b =>
      (expect plus f p (bump a i) b + expect plus f q a (bump b i))/2

def mse (p : Plan 256) (plus : Bool) : ℝ :=
  expect plus (fun z => (z - if plus then 39985/40000 else 15/40000)^2)
    p (fun _ => 0) (fun _ => 0)

end ThresholdHC.Revisits.Affinity
end
