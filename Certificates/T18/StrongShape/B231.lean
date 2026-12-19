import T18.StrongShape.B228

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3407 leaf positions. -/
theorem part503_ok : Verified part503 (above (above (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 117 23) :=
  Verified.batch (n := 3407) (t := part503Word) (b := (above (above (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 117 23)) (by decide +kernel)

end
end Thomson18.Strong
