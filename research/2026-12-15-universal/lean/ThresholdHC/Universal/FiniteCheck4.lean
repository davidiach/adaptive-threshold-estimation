import ThresholdHC.Universal.FiniteDomain

/-! Sign checks for the integer budgets in [1063, 1143). -/
namespace ThresholdHC.Universal.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem b1063 : Valid 1063 1079 := batch 1063 16 (by decide +kernel)
private theorem b1079 : Valid 1079 1095 := batch 1079 16 (by decide +kernel)
private theorem b1095 : Valid 1095 1111 := batch 1095 16 (by decide +kernel)
private theorem b1111 : Valid 1111 1127 := batch 1111 16 (by decide +kernel)
private theorem b1127 : Valid 1127 1143 := batch 1127 16 (by decide +kernel)

theorem checked4 : Valid 1063 1143 :=
  (chain (chain b1063
    b1079)
    (chain b1095
    (chain b1111
    b1127)))

end ThresholdHC.Universal.Finite
