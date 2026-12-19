import T18.StrongShape.B218

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3466 leaf positions. -/
theorem part518_ok : Verified part518 (above (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) :=
  Verified.batch (n := 3466) (t := part518Word) (b := (above (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23)) (by decide +kernel)

end
end Thomson18.Strong
