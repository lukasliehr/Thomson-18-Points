import T18.StrongShape.B253

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3219 leaf positions. -/
theorem part583_ok : Verified part583 (below (above (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23) :=
  Verified.batch (n := 3219) (t := part583Word) (b := (below (above (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23)) (by decide +kernel)

end
end Thomson18.Strong
