import ThresholdHC.SharpConstants.FiveGame

/-!
# Five-flip saddle point equations

The derivative is the partial derivative of the endpoint risk with respect
to the endpoint mass. Each score is held fixed during differentiation.
-/
noncomputable section
namespace ThresholdHC.SharpConstants.Five.Fixed

def paymentDerivative (t : ℝ) (z : Pay) : ℝ :=
  -(z.A - 15/16*z.A^2) +
  (t*z.B-(1+3*t)/4*z.B^2)/2 - (1-t)/2*(z.B-3/4*z.B^2) +
  (t*z.C-(1+t^2)/2*z.C^2)/4 - (1-t)/4*(z.C-t*z.C^2) +
  (t*z.D-z.D^2)/8 - (1-t)/8*z.D +
  (1-t)/2*(t*z.E-z.E^2) - (1-t)^2/4*z.E

def mixturePay (t b : ℝ) : Pay :=
  ⟨8*b*t/(1+b*(1+15*t)), 2*b*(1-t)*t/(1+b*(1-t)*(1+3*t)),
    b*(1-t)*t/(1+b*(1-t)*(1+t^2)), b*(1-t)*t/(2*(1+b*(1-t))),
    b*(1-t)^2*t/(2*(1+b*(1-t)^2))⟩

structure CommonRoot (t b : ℝ) : Prop where
  tl : 548042870300842/10^15 ≤ t
  th : t ≤ 548042870300845/10^15
  bl : 25806151755042/10^15 ≤ b
  bh : b ≤ 25806151755046/10^15
  equal : P t (mixturePay t b) = P 0 (mixturePay t b)*(1-slope*t)^2
  stationary : paymentDerivative t (mixturePay t b) + 2*slope*P 0 (mixturePay t b)*(1-slope*t) = 0

def bestPay (t : ℝ) : Pay :=
  ⟨8*t/(1+15*t), 2*t/(1+3*t), t/(1+t^2), t/2, t/2⟩

def localSlope (t : ℝ) : ℝ :=
  paymentDerivative t (bestPay t)*(1-slope*t) + 2*slope*P t (bestPay t)

structure KnownRoot (t : ℝ) : Prop where
  tl : 12045975798853/10^15 ≤ t
  th : t ≤ 12045975798855/10^15
  stationary : localSlope t = 0

end ThresholdHC.SharpConstants.Five.Fixed
end
