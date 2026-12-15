import ThresholdHC.Universal.GridFastCodes

namespace ThresholdHC.Universal.Series.Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem checked000 : checkFast 0 1 4 false false false = true := by
  decide +kernel

theorem checked001 : checkFast 0 1 4 false false true = true := by
  decide +kernel

end ThresholdHC.Universal.Series.Grid
