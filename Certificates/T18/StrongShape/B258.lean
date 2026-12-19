import T18.StrongShape.B257

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3199 leaf positions. -/
theorem part895_ok : Verified part895 (above (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) :=
  Verified.batch (n := 3199) (t := part895Word) (b := (above (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23)) (by decide +kernel)

end
end Thomson18.Strong
