import T18.GraphBoundsBernSSD
import T18.GraphBoundsBernBox

namespace Thomson18.Crossing.Bern.CrossSSD

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨390,744⟩ ⟨390,744⟩ ⟨350,641⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨390,744⟩ ⟨390,744⟩ ⟨350,641⟩ :=
  Sign.on_gram sign cone_ok

end Thomson18.Crossing.Bern.CrossSSD
