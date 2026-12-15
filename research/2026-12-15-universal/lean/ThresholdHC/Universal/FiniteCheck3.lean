import ThresholdHC.Universal.FiniteDomain

/-! Sign checks for the integer budgets in [951, 1063). -/
namespace ThresholdHC.Universal.Finite
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem b951 : Valid 951 967 := batch 951 16 (by decide +kernel)
private theorem b967 : Valid 967 983 := batch 967 16 (by decide +kernel)
private theorem b983 : Valid 983 999 := batch 983 16 (by decide +kernel)
private theorem b999 : Valid 999 1015 := batch 999 16 (by decide +kernel)
private theorem b1015 : Valid 1015 1031 := batch 1015 16 (by decide +kernel)
private theorem b1031 : Valid 1031 1047 := batch 1031 16 (by decide +kernel)
private theorem b1047 : Valid 1047 1063 := batch 1047 16 (by decide +kernel)

theorem checked3 : Valid 951 1063 :=
  (chain (chain b951
    (chain b967
    b983))
    (chain (chain b999
    b1015)
    (chain b1031
    b1047)))

end ThresholdHC.Universal.Finite
