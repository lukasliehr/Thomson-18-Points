import T18.StrongShape.B255

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3193 leaf positions. -/
theorem part860_ok : Verified part860 (below (above (above (below (below full 49 10) 17 22) 139 22) 33 23) 22 23) :=
  Verified.batch (n := 3193) (t := part860Word) (b := (below (above (above (below (below full 49 10) 17 22) 139 22) 33 23) 22 23)) (by decide +kernel)

end
end Thomson18.Strong
