import T18.StrongShape.B242

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3288 leaf positions. -/
theorem part174_ok : Verified part174 (above (below (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23) 48 23) :=
  Verified.batch (n := 3288) (t := part174Word) (b := (above (below (below (below (below (below (below (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) 152 23) 149 22) 147 23) 4 23) 3 23) 48 23)) (by decide +kernel)

end
end Thomson18.Strong
