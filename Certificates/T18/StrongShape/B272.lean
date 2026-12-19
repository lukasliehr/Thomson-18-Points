import T18.StrongShape.B267

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3093 leaf positions. -/
theorem part456_ok : Verified part456 (above (above (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23) 17 23) :=
  Verified.batch (n := 3093) (t := part456Word) (b := (above (above (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
