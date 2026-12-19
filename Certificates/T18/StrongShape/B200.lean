import T18.StrongShape.B196

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3645 leaf positions. -/
theorem part336_ok : Verified part336 (above (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) :=
  Verified.batch (n := 3645) (t := part336Word) (b := (above (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23)) (by decide +kernel)

end
end Thomson18.Strong
