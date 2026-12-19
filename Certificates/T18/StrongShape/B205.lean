import T18.StrongShape.B202

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3556 leaf positions. -/
theorem part529_ok : Verified part529 (below (below (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22) 67 22) :=
  Verified.batch (n := 3556) (t := part529Word) (b := (below (below (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22) 67 22)) (by decide +kernel)

end
end Thomson18.Strong
