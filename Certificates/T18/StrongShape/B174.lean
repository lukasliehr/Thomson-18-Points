import T18.StrongShape.B173

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3894 leaf positions. -/
theorem part498_ok : Verified part498 (above (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) :=
  Verified.batch (n := 3894) (t := part498Word) (b := (above (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
