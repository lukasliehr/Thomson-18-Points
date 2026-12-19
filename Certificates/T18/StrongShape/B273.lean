import T18.StrongShape.B272

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3068 leaf positions. -/
theorem part814_ok : Verified part814 (above (below (below (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8) 1 22) 131 23) :=
  Verified.batch (n := 3068) (t := part814Word) (b := (above (below (below (below (below (below (below (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) 113 22) 20 22) 39 22) 29 8) 1 22) 131 23)) (by decide +kernel)

end
end Thomson18.Strong
