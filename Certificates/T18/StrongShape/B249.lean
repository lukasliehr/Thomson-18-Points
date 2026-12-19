import T18.StrongShape.B246

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3262 leaf positions. -/
theorem part446_ok : Verified part446 (below (below (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22) 17 23) :=
  Verified.batch (n := 3262) (t := part446Word) (b := (below (below (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
