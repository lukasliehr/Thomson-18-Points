import T18.StrongShape.B219

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3453 leaf positions. -/
theorem part821_ok : Verified part821 (above (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) :=
  Verified.batch (n := 3453) (t := part821Word) (b := (above (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23)) (by decide +kernel)

end
end Thomson18.Strong
