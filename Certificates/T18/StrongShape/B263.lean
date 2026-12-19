import T18.StrongShape.B259

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3173 leaf positions. -/
theorem part232_ok : Verified part232 (above (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) :=
  Verified.batch (n := 3173) (t := part232Word) (b := (above (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
