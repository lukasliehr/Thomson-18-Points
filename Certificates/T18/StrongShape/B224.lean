import T18.StrongShape.B220

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3442 leaf positions. -/
theorem part552_ok : Verified part552 (above (below (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22) 117 22) :=
  Verified.batch (n := 3442) (t := part552Word) (b := (above (below (below (below (above (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 152 22) 75 22) 62 22) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
