import T18.StrongShape.B098

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4482 leaf positions. -/
theorem part153_ok : Verified part153 (above (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) :=
  Verified.batch (n := 4482) (t := part153Word) (b := (above (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
