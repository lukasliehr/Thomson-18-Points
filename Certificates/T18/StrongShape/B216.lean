import T18.StrongShape.B213

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3517 leaf positions. -/
theorem part541_ok : Verified part541 (below (above (above (below full 108 10) 131 22) 20 22) 80 22) :=
  Verified.batch (n := 3517) (t := part541Word) (b := (below (above (above (below full 108 10) 131 22) 20 22) 80 22)) (by decide +kernel)

end
end Thomson18.Strong
