import T18.StrongShape.B138

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4119 leaf positions. -/
theorem part598_ok : Verified part598 (above (below (below (below full 20 12) 135 22) 131 22) 7 8) :=
  Verified.batch (n := 4119) (t := part598Word) (b := (above (below (below (below full 20 12) 135 22) 131 22) 7 8)) (by decide +kernel)

end
end Thomson18.Strong
