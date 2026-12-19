import T18.StrongShape.B270

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3040 leaf positions. -/
theorem part30_ok : Verified part30 (above (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22) :=
  Verified.batch (n := 3040) (t := part30Word) (b := (above (below (below (below (below (below full 17 12) 21 22) 19 22) 48 22) 33 10) 54 22)) (by decide +kernel)

end
end Thomson18.Strong
