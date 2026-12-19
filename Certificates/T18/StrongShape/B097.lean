import T18.StrongShape.B093

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4487 leaf positions. -/
theorem part597_ok : Verified part597 (below (below (below (below full 20 12) 135 22) 131 22) 7 8) :=
  Verified.batch (n := 4487) (t := part597Word) (b := (below (below (below (below full 20 12) 135 22) 131 22) 7 8)) (by decide +kernel)

end
end Thomson18.Strong
