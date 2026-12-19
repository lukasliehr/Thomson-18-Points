import T18.StrongShape.B268

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3122 leaf positions. -/
theorem part499_ok : Verified part499 (below (below (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) :=
  Verified.batch (n := 3122) (t := part499Word) (b := (below (below (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
