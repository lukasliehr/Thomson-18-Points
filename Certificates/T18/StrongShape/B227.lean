import T18.StrongShape.B223

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3430 leaf positions. -/
theorem part771_ok : Verified part771 (above (below (below (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9) 131 23) 117 23) :=
  Verified.batch (n := 3430) (t := part771Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) 81 22) 122 8) 6 9) 131 23) 117 23)) (by decide +kernel)

end
end Thomson18.Strong
