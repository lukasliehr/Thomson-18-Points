import T18.StrongShape.B179

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3840 leaf positions. -/
theorem part171_ok : Verified part171 (above (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) :=
  Verified.batch (n := 3840) (t := part171Word) (b := (above (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
