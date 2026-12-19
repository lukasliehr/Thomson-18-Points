import T18.StrongShape.B192

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3658 leaf positions. -/
theorem part852_ok : Verified part852 (below (below (above (above (below full 87 9) 75 22) 38 23) 113 23) 80 23) :=
  Verified.batch (n := 3658) (t := part852Word) (b := (below (below (above (above (below full 87 9) 75 22) 38 23) 113 23) 80 23)) (by decide +kernel)

end
end Thomson18.Strong
