import T18.StrongShape.B047

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4800 leaf positions. -/
theorem part401_ok : Verified part401 (above (above (below (below (below (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22) 69 22) 138 22) 105 22) 82 22) :=
  Verified.batch (n := 4800) (t := part401Word) (b := (above (above (below (below (below (below (below (above (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 98 22) 0 22) 22 22) 69 22) 138 22) 105 22) 82 22)) (by decide +kernel)

end
end Thomson18.Strong
