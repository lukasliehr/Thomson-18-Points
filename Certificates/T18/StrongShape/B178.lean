import T18.StrongShape.B175

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3864 leaf positions. -/
theorem part505_ok : Verified part505 (below (above (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 149 22) :=
  Verified.batch (n := 3864) (t := part505Word) (b := (below (above (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
