import T18.StrongShape.B099

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4420 leaf positions. -/
theorem part237_ok : Verified part237 (above (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) :=
  Verified.batch (n := 4420) (t := part237Word) (b := (above (above (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
