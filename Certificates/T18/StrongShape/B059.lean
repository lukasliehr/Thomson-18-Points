import T18.StrongShape.B054

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4757 leaf positions. -/
theorem part337_ok : Verified part337 (below (below (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 22) :=
  Verified.batch (n := 4757) (t := part337Word) (b := (below (below (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
