import T18.StrongShape.B009

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5034 leaf positions. -/
theorem part137_ok : Verified part137 (below (below (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9) 149 22) :=
  Verified.batch (n := 5034) (t := part137Word) (b := (below (below (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
