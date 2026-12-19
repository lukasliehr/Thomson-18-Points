import T18.StrongShape.B275

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3033 leaf positions. -/
theorem part896_ok : Verified part896 (below (above (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) :=
  Verified.batch (n := 3033) (t := part896Word) (b := (below (above (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22)) (by decide +kernel)

end
end Thomson18.Strong
