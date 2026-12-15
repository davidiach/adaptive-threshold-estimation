import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked210 : checkFast 1 2 2 false true false = true := by
  decide +kernel

theorem checked211 : checkFast 1 2 2 false true true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
