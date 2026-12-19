import T18.StrongShape.B265

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3125 leaf positions. -/
theorem part557_ok : Verified part557 (above (below (above (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 22) :=
  Verified.batch (n := 3125) (t := part557Word) (b := (above (below (above (above (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 45 8) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
