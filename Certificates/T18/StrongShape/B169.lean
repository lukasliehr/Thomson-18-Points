import T18.StrongShape.B167

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3940 leaf positions. -/
theorem part149_ok : Verified part149 (above (below (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23) 113 23) :=
  Verified.batch (n := 3940) (t := part149Word) (b := (above (below (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
