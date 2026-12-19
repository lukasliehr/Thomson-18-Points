import T18.StrongShape.B106

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4360 leaf positions. -/
theorem part76_ok : Verified part76 (above (below (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10) 81 22) :=
  Verified.batch (n := 4360) (t := part76Word) (b := (above (below (below (below (above (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 73 8) 121 23) 125 10) 81 22)) (by decide +kernel)

end
end Thomson18.Strong
