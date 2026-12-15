import ThresholdHC.Universal.FiniteRows

namespace ThresholdHC.Universal.Finite
open PackedPoly
def endpoint (m N : ℕ) : Bool :=
  let v := compute m N (lit 1) (lit 1)
  test (bits N) v.1 && test (bits N) v.2

def accepts (m : ℕ) :=
  let N := (m+9)/16
  pass m N && endpoint m N

def Valid (l u : ℕ) := ∀ m : ℕ, l ≤ m → m < u → accepts m = true

theorem batch (l n : ℕ) (h : (List.range n).all (fun i => accepts (l+i)) = true) :
    Valid l (l+n) := by
  intro m hlo hhi
  have hh := List.all_eq_true.mp h (m-l) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hlo] at hh

theorem chain {l m u : ℕ} (a : Valid l m) (b : Valid m u) : Valid l u := by
  intro i hi hu
  rcases Nat.lt_or_ge i m with h|h
  · exact a i hi h
  · exact b i h hu

end ThresholdHC.Universal.Finite
