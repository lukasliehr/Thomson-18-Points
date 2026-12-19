import T18.StrongShape.B063

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4691 leaf positions. -/
theorem part226_ok : Verified part226 (below (above (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 87 23) :=
  Verified.batch (n := 4691) (t := part226Word) (b := (below (above (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 87 23)) (by decide +kernel)

end
end Thomson18.Strong
