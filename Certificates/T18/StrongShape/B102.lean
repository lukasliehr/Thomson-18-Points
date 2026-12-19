import T18.StrongShape.B100

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4465 leaf positions. -/
theorem part233_ok : Verified part233 (below (below (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8) 17 23) :=
  Verified.batch (n := 4465) (t := part233Word) (b := (below (below (below (below (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 87 23) 45 8) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
