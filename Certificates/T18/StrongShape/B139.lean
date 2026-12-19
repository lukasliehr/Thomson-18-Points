import T18.StrongShape.B135

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4130 leaf positions. -/
theorem part621_ok : Verified part621 full :=
  Verified.batch (n := 4130) (t := part621Word) (b := full) (by decide +kernel)

end
end Thomson18.Strong
