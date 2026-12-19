import T18.StrongShape.B193

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3676 leaf positions. -/
theorem part560_ok : Verified part560 (below (below (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23) 113 23) :=
  Verified.batch (n := 3676) (t := part560Word) (b := (below (below (below (below (below (below (below full 143 22) 118 11) 92 9) 94 23) 147 23) 33 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
