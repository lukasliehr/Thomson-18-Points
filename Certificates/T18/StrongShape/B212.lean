import T18.StrongShape.B209

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3533 leaf positions. -/
theorem part33_ok : Verified part33 (below (below (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10) 152 23) :=
  Verified.batch (n := 3533) (t := part33Word) (b := (below (below (below (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) 33 10) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
