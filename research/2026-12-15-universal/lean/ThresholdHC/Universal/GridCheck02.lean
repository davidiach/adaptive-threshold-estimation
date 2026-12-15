import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked020 : checkFast 0 1 4 true false false = true := by
  decide +kernel

theorem checked021 : checkFast 0 1 4 true false true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
