import T18.StrongShape.B082

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4575 leaf positions. -/
theorem part109_ok : Verified part109 (below (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7) 4 23) :=
  Verified.batch (n := 4575) (t := part109Word) (b := (below (below (below (below (below (below (below (above (below (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 1 22) 152 23) 17 23) 33 22) 149 22) 82 7) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
