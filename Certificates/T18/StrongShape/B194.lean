import T18.StrongShape.B190

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3694 leaf positions. -/
theorem part478_ok : Verified part478 (below (above (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22) 105 22) :=
  Verified.batch (n := 3694) (t := part478Word) (b := (below (above (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
