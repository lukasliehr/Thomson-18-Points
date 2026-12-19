import T18.StrongShape.B226

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3413 leaf positions. -/
theorem part29_ok : Verified part29 (above (below (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22) 150 23) :=
  Verified.batch (n := 3413) (t := part29Word) (b := (above (below (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22) 150 23)) (by decide +kernel)

end
end Thomson18.Strong
