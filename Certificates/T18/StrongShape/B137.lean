import T18.StrongShape.B132

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4166 leaf positions. -/
theorem part539_ok : Verified part539 (above (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) :=
  Verified.batch (n := 4166) (t := part539Word) (b := (above (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
