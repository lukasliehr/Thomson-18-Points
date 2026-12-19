import T18.StrongShape.B161

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3971 leaf positions. -/
theorem part343_ok : Verified part343 (above (below (above (below (below full 108 11) 20 12) 87 22) 93 22) 131 22) :=
  Verified.batch (n := 3971) (t := part343Word) (b := (above (below (above (below (below full 108 11) 20 12) 87 22) 93 22) 131 22)) (by decide +kernel)

end
end Thomson18.Strong
