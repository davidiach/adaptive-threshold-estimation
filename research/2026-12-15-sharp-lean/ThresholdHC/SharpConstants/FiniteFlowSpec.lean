import ThresholdHC.SharpConstants.FiniteFlow

namespace ThresholdHC.SharpConstants.FlowCheck

def Sound (w : ℕ → ℕ) : Prop := ∀ n < 1024, test n (w n) (w (n+1)) = true

def edge (w : ℕ → ℕ) (n : ℕ) := w n % 100

def z (w : ℕ → ℕ) (n j : ℕ) := readScore (w n) j

end ThresholdHC.SharpConstants.FlowCheck
