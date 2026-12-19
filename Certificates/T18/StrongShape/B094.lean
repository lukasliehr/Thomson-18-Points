import T18.StrongShape.B091

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4513 leaf positions. -/
theorem part510_ok : Verified part510 (below (below (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 17 22) :=
  Verified.batch (n := 4513) (t := part510Word) (b := (below (below (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
