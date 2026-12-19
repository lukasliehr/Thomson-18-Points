import T18.StrongShape.B123

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4211 leaf positions. -/
theorem part5_ok : Verified part5 (below (below (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22) 4 22) :=
  Verified.batch (n := 4211) (t := part5Word) (b := (below (below (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
