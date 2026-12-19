import T18.StrongShape.B015

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4993 leaf positions. -/
theorem part229_ok : Verified part229 (below (below (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22) 17 23) :=
  Verified.batch (n := 4993) (t := part229Word) (b := (below (below (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
