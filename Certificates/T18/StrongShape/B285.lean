import T18.StrongShape.B283

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2958 leaf positions. -/
theorem part82_ok : Verified part82 (below (above (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) :=
  Verified.batch (n := 2958) (t := part82Word) (b := (below (above (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
