import T18.StrongShape.B273

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3017 leaf positions. -/
theorem part183_ok : Verified part183 (below (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) :=
  Verified.batch (n := 3017) (t := part183Word) (b := (below (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
