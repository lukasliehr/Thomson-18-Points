import T18.StrongShape.B225

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3416 leaf positions. -/
theorem part71_ok : Verified part71 (above (above (below (below full 138 22) 117 13) 39 23) 4 22) :=
  Verified.batch (n := 3416) (t := part71Word) (b := (above (above (below (below full 138 22) 117 13) 39 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
