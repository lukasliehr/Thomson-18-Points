import T18.StrongShape.B227

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3410 leaf positions. -/
theorem part792_ok : Verified part792 (below (below (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22) 151 23) :=
  Verified.batch (n := 3410) (t := part792Word) (b := (below (below (below (below (below (below (above (above (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 17 23) 122 8) 93 22) 39 22) 81 22) 20 22) 151 23)) (by decide +kernel)

end
end Thomson18.Strong
