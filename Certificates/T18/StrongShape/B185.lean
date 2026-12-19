import T18.StrongShape.B180

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3767 leaf positions. -/
theorem part844_ok : Verified part844 (below (above (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22) 131 23) :=
  Verified.batch (n := 3767) (t := part844Word) (b := (below (above (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22) 131 23)) (by decide +kernel)

end
end Thomson18.Strong
