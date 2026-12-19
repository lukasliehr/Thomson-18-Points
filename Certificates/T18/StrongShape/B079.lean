import T18.StrongShape.B075

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4627 leaf positions. -/
theorem part73_ok : Verified part73 (below (below (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 93 22) :=
  Verified.batch (n := 4627) (t := part73Word) (b := (below (below (below (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 112 23) 93 22)) (by decide +kernel)

end
end Thomson18.Strong
