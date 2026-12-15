import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked200 : checkFast 1 2 2 false false false = true := by
  decide +kernel

theorem checked201 : checkFast 1 2 2 false false true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
