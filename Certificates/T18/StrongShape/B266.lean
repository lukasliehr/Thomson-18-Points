import T18.StrongShape.B262

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3150 leaf positions. -/
theorem part193_ok : Verified part193 (above (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) :=
  Verified.batch (n := 3150) (t := part193Word) (b := (above (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9)) (by decide +kernel)

end
end Thomson18.Strong
