import T18.StrongShape.B284

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2941 leaf positions. -/
theorem part808_ok : Verified part808 (above (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) :=
  Verified.batch (n := 2941) (t := part808Word) (b := (above (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8)) (by decide +kernel)

end
end Thomson18.Strong
