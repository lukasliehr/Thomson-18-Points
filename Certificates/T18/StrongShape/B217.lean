import T18.StrongShape.B214

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3504 leaf positions. -/
theorem part836_ok : Verified part836 (below (below (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22) 151 23) :=
  Verified.batch (n := 3504) (t := part836Word) (b := (below (below (below (below (below (below (below (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 6 9) 4 22) 20 22) 62 22) 113 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
