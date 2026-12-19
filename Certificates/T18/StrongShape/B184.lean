import T18.StrongShape.B181

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3792 leaf positions. -/
theorem part381_ok : Verified part381 (above (below (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22) 5 22) :=
  Verified.batch (n := 3792) (t := part381Word) (b := (above (below (below (above (below (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) 82 22) 22 22) 98 22) 5 22)) (by decide +kernel)

end
end Thomson18.Strong
