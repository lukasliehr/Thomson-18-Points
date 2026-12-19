import T18.StrongShape.B215

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3470 leaf positions. -/
theorem part459_ok : Verified part459 (above (below (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 108 23) :=
  Verified.batch (n := 3470) (t := part459Word) (b := (above (below (above (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 108 23)) (by decide +kernel)

end
end Thomson18.Strong
