import T18.StrongShape.B143

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4106 leaf positions. -/
theorem part450_ok : Verified part450 (below (below (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23) 143 22) :=
  Verified.batch (n := 4106) (t := part450Word) (b := (below (below (above (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 66 23) 143 22)) (by decide +kernel)

end
end Thomson18.Strong
