import T18.StrongShape.B145

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4094 leaf positions. -/
theorem part40_ok : Verified part40 (below (below (below (above (below full 17 12) 21 22) 33 10) 48 22) 19 22) :=
  Verified.batch (n := 4094) (t := part40Word) (b := (below (below (below (above (below full 17 12) 21 22) 33 10) 48 22) 19 22)) (by decide +kernel)

end
end Thomson18.Strong
