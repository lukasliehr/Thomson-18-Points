import T18.StrongShape.B087

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4535 leaf positions. -/
theorem part165_ok : Verified part165 (below (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) :=
  Verified.batch (n := 4535) (t := part165Word) (b := (below (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23)) (by decide +kernel)

end
end Thomson18.Strong
