import T18.GraphBoundsBernXXY
import T18.GraphBoundsBernBox

namespace Thomson18.Crossing.Bern.CrossXXY

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨-1000,744⟩ ⟨-1000,744⟩ ⟨-1000,744⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨-1000,744⟩ ⟨-1000,744⟩ ⟨-1000,744⟩ :=
  Sign.on_gram sign cone_ok

end Thomson18.Crossing.Bern.CrossXXY
