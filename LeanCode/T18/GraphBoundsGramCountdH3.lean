import T18.GraphBoundsBernCountdH3
import T18.GraphBoundsBernBox

namespace Thomson18.Crossing.Bern.CountdH3

set_option maxHeartbeats 0
set_option maxRecDepth 40000

theorem cone_ok : ConeOK box negDet scale ⟨370,750⟩ ⟨370,750⟩ ⟨370,750⟩ := by
  unfold ConeOK
  decide +kernel

theorem gram_valid : GramValid box slack ⟨370,750⟩ ⟨370,750⟩ ⟨370,750⟩ :=
  Sign.on_gram sign cone_ok

end Thomson18.Crossing.Bern.CountdH3
