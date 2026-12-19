import T18.StrongShape.B017

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4991 leaf positions. -/
theorem part511_ok : Verified part511 (above (below (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 17 22) :=
  Verified.batch (n := 4991) (t := part511Word) (b := (above (below (below (above (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 75 22) 117 23) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
