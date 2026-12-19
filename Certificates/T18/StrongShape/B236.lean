import T18.StrongShape.B232

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3377 leaf positions. -/
theorem part324_ok : Verified part324 (above (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) :=
  Verified.batch (n := 3377) (t := part324Word) (b := (above (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22)) (by decide +kernel)

end
end Thomson18.Strong
