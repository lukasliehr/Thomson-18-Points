import T18.StrongShape.B149

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4082 leaf positions. -/
theorem part512_ok : Verified part512 (below (below (below (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22) 62 22) 105 23) :=
  Verified.batch (n := 4082) (t := part512Word) (b := (below (below (below (below (below (above (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 146 23) 17 23) 152 22) 62 22) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
