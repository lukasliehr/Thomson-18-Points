import T18.StrongShape.B111

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4337 leaf positions. -/
theorem part196_ok : Verified part196 (above (above (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 37 23) :=
  Verified.batch (n := 4337) (t := part196Word) (b := (above (above (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
