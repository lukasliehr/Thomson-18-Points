import T18.StrongShape.B041

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4833 leaf positions. -/
theorem part285_ok : Verified part285 (below (above (below (below (below full 8 22) 148 21) 5 22) 102 10) 124 22) :=
  Verified.batch (n := 4833) (t := part285Word) (b := (below (above (below (below (below full 8 22) 148 21) 5 22) 102 10) 124 22)) (by decide +kernel)

end
end Thomson18.Strong
