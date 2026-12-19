import T18.StrongShape.B033

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4871 leaf positions. -/
theorem part223_ok : Verified part223 (below (below (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23) 62 22) :=
  Verified.batch (n := 4871) (t := part223Word) (b := (below (below (above (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) 150 23) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
