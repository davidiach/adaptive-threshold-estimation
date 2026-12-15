import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked110 : checkFast 1 2 4 false true false = true := by
  decide +kernel

theorem checked111 : checkFast 1 2 4 false true true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
