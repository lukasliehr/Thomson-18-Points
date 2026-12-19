import T18.StrongShape.B105

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4387 leaf positions. -/
theorem part388_ok : Verified part388 (below (below (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22) 138 22) :=
  Verified.batch (n := 4387) (t := part388Word) (b := (below (below (above (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 68 22) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
