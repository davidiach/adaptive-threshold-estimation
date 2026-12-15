import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked030 : checkFast 0 1 4 true true false = true := by
  decide +kernel

theorem checked031 : checkFast 0 1 4 true true true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
