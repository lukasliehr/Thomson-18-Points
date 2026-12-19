import T18.StrongShape.B060

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4722 leaf positions. -/
theorem part396_ok : Verified part396 (above (below (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22) 82 22) :=
  Verified.batch (n := 4722) (t := part396Word) (b := (above (below (below (above (above (below (below (above (below (below full 129 9) 123 10) 3 22) 103 22) 5 23) 105 22) 67 22) 87 22) 98 22) 82 22)) (by decide +kernel)

end
end Thomson18.Strong
