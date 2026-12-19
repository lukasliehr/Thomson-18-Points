import T18.StrongShape.B263

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3168 leaf positions. -/
theorem part801_ok : Verified part801 (above (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9) 151 23) :=
  Verified.batch (n := 3168) (t := part801Word) (b := (above (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) 20 22) 81 22) 39 23) 6 9) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
