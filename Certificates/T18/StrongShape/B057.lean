import T18.StrongShape.B055

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4774 leaf positions. -/
theorem part545_ok : Verified part545 (below (below (above (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 23) :=
  Verified.batch (n := 4774) (t := part545Word) (b := (below (below (above (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
