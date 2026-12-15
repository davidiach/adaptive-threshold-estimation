import ThresholdHC.Universal.GridClose
import ThresholdHC.Universal.GridCheck00
import ThresholdHC.Universal.GridCheck01
import ThresholdHC.Universal.GridCheck02
import ThresholdHC.Universal.GridCheck03
import ThresholdHC.Universal.GridCheck10
import ThresholdHC.Universal.GridCheck11
import ThresholdHC.Universal.GridCheck12
import ThresholdHC.Universal.GridCheck13
import ThresholdHC.Universal.GridCheck20
import ThresholdHC.Universal.GridCheck21
import ThresholdHC.Universal.GridCheck22
import ThresholdHC.Universal.GridCheck23

namespace ThresholdHC.Universal.Series.Grid

/-- Three gap charts, two budget ratios, two Wallis endpoints and two truncations. -/
theorem all_checks : Checks := by
  intro l h q hc hi low last
  rcases hc with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    cases hi <;> cases low <;> cases last
  · exact checked000
  · exact checked001
  · exact checked010
  · exact checked011
  · exact checked020
  · exact checked021
  · exact checked030
  · exact checked031
  · exact checked100
  · exact checked101
  · exact checked110
  · exact checked111
  · exact checked120
  · exact checked121
  · exact checked130
  · exact checked131
  · exact checked200
  · exact checked201
  · exact checked210
  · exact checked211
  · exact checked220
  · exact checked221
  · exact checked230
  · exact checked231

end ThresholdHC.Universal.Series.Grid
