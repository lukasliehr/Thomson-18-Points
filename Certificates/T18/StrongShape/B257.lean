import T18.StrongShape.B254

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3204 leaf positions. -/
theorem part372_ok : Verified part372 (above (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) :=
  Verified.batch (n := 3204) (t := part372Word) (b := (above (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22)) (by decide +kernel)

end
end Thomson18.Strong
