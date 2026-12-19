import T18.StrongShape.B239

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3291 leaf positions. -/
theorem part634_ok : Verified part634 (above (below (below full 10 9) 146 9) 118 8) :=
  Verified.batch (n := 3291) (t := part634Word) (b := (above (below (below full 10 9) 146 9) 118 8)) (by decide +kernel)

end
end Thomson18.Strong
