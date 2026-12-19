import T18.StrongShape.B230

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3406 leaf positions. -/
theorem part521_ok : Verified part521 (below (above (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22) 105 22) :=
  Verified.batch (n := 3406) (t := part521Word) (b := (below (above (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
