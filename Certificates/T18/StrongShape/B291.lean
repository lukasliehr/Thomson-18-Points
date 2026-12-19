import T18.StrongShape.B288

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2907 leaf positions. -/
theorem part572_ok : Verified part572 (above (below (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8) 103 9) :=
  Verified.batch (n := 2907) (t := part572Word) (b := (above (below (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8) 103 9)) (by decide +kernel)

end
end Thomson18.Strong
