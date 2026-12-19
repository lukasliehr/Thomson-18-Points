import T18.StrongShape.B103

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4401 leaf positions. -/
theorem part875_ok : Verified part875 (below (below (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 4 22) :=
  Verified.batch (n := 4401) (t := part875Word) (b := (below (below (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
