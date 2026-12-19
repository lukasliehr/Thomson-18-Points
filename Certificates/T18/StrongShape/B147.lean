import T18.StrongShape.B146

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4101 leaf positions. -/
theorem part663_ok : Verified part663 full :=
  Verified.batch (n := 4101) (t := part663Word) (b := full) (by decide +kernel)

end
end Thomson18.Strong
