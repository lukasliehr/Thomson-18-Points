import T18.StrongShape.B001

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5078 leaf positions. -/
theorem part55_ok : Verified part55 (below (above (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23) 62 23) :=
  Verified.batch (n := 5078) (t := part55Word) (b := (below (above (below (below (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 59 8) 112 23) 62 23)) (by decide +kernel)

end
end Thomson18.Strong
