import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked220 : checkFast 1 2 2 true false false = true := by
  decide +kernel

theorem checked221 : checkFast 1 2 2 true false true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
