import T18.StrongShape.B151

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4023 leaf positions. -/
theorem part585_ok : Verified part585 (above (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) :=
  Verified.batch (n := 4023) (t := part585Word) (b := (above (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22)) (by decide +kernel)

end
end Thomson18.Strong
