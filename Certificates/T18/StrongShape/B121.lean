import T18.StrongShape.B117

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4293 leaf positions. -/
theorem part363_ok : Verified part363 (below (below (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22) 22 22) :=
  Verified.batch (n := 4293) (t := part363Word) (b := (below (below (below (below (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 143 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
