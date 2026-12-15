import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked230 : checkFast 1 2 2 true true false = true := by
  decide +kernel

theorem checked231 : checkFast 1 2 2 true true true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
