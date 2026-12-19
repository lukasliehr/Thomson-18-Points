import T18.StrongShape.B245

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3275 leaf positions. -/
theorem part543_ok : Verified part543 (above (below (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23) 17 22) :=
  Verified.batch (n := 3275) (t := part543Word) (b := (above (below (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
