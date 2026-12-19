import T18.StrongShape.B156

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4011 leaf positions. -/
theorem part321_ok : Verified part321 (below (below (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23) 113 22) :=
  Verified.batch (n := 4011) (t := part321Word) (b := (below (below (below (below (below (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) 29 9) 38 22) 39 23) 113 22)) (by decide +kernel)

end
end Thomson18.Strong
