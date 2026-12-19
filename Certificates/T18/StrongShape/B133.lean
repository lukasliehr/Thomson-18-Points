import T18.StrongShape.B131

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4181 leaf positions. -/
theorem part807_ok : Verified part807 (above (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) :=
  Verified.batch (n := 4181) (t := part807Word) (b := (above (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9)) (by decide +kernel)

end
end Thomson18.Strong
