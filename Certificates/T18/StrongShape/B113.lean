import T18.StrongShape.B109

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4337 leaf positions. -/
theorem part66_ok : Verified part66 (below (above (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22) 33 22) :=
  Verified.batch (n := 4337) (t := part66Word) (b := (below (above (below (below (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) 59 8) 81 22) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
