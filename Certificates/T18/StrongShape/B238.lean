import T18.StrongShape.B235

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3332 leaf positions. -/
theorem part740_ok : Verified part740 (above (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) :=
  Verified.batch (n := 3332) (t := part740Word) (b := (above (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22)) (by decide +kernel)

end
end Thomson18.Strong
