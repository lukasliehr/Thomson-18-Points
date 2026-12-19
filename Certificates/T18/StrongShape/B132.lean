import T18.StrongShape.B129

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4197 leaf positions. -/
theorem part548_ok : Verified part548 (below (below (below (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 75 22) 117 22) :=
  Verified.batch (n := 4197) (t := part548Word) (b := (below (below (below (below (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 17 23) 75 22) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
