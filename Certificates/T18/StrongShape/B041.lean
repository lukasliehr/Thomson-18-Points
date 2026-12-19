import T18.StrongShape.B038

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4859 leaf positions. -/
theorem part482_ok : Verified part482 (below (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23) :=
  Verified.batch (n := 4859) (t := part482Word) (b := (below (below (below (below (below (below (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 54 22) 105 23) 146 23) 152 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
