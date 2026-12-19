import T18.StrongShape.B005

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5070 leaf positions. -/
theorem part159_ok : Verified part159 (below (below (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22) 149 22) :=
  Verified.batch (n := 5070) (t := part159Word) (b := (below (below (below (below (below (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) 152 23) 82 8) 1 22) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
