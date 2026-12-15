import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked120 : checkFast 1 2 4 true false false = true := by
  decide +kernel

theorem checked121 : checkFast 1 2 4 true false true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
