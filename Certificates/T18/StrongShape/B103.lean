import T18.StrongShape.B101

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4460 leaf positions. -/
theorem part70_ok : Verified part70 (below (above (below (below full 138 22) 117 13) 39 23) 4 22) :=
  Verified.batch (n := 4460) (t := part70Word) (b := (below (above (below (below full 138 22) 117 13) 39 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
