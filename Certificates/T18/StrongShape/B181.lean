import T18.StrongShape.B178

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3833 leaf positions. -/
theorem part910_ok : Verified part910 (below (above (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22) :=
  Verified.batch (n := 3833) (t := part910Word) (b := (below (above (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
