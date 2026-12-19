import T18.StrongShape.B199

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3561 leaf positions. -/
theorem part845_ok : Verified part845 (above (above (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22) 131 23) :=
  Verified.batch (n := 3561) (t := part845Word) (b := (above (above (below (below (below (below (below (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) 113 23) 62 22) 4 22) 6 9) 17 22) 131 23)) (by decide +kernel)

end
end Thomson18.Strong
