import T18.StrongShape.B006

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5040 leaf positions. -/
theorem part172_ok : Verified part172 (above (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) :=
  Verified.batch (n := 5040) (t := part172Word) (b := (above (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9)) (by decide +kernel)

end
end Thomson18.Strong
