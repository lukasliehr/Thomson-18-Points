import T18.StrongShape.B140

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4122 leaf positions. -/
theorem part4_ok : Verified part4 (below (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) :=
  Verified.batch (n := 4122) (t := part4Word) (b := (below (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22)) (by decide +kernel)

end
end Thomson18.Strong
