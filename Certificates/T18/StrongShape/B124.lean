import T18.StrongShape.B121

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4255 leaf positions. -/
theorem part822_ok : Verified part822 (below (below (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9) 38 23) :=
  Verified.batch (n := 4255) (t := part822Word) (b := (below (below (below (below (below (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 20 22) 62 22) 6 9) 38 23)) (by decide +kernel)

end
end Thomson18.Strong
