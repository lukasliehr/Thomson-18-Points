import T18.StrongShape.B115

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4318 leaf positions. -/
theorem part865_ok : Verified part865 (below (below (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9) 75 22) :=
  Verified.batch (n := 4318) (t := part865Word) (b := (below (below (above (below (below (below full 80 9) 122 22) 39 22) 144 22) 69 9) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
