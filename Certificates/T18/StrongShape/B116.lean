import T18.StrongShape.B113

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4327 leaf positions. -/
theorem part568_ok : Verified part568 (above (below (below (above full 143 22) 118 12) 94 22) 82 22) :=
  Verified.batch (n := 4327) (t := part568Word) (b := (above (below (below (above full 143 22) 118 12) 94 22) 82 22)) (by decide +kernel)

end
end Thomson18.Strong
