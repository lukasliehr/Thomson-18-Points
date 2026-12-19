import T18.StrongShape.B127

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4208 leaf positions. -/
theorem part369_ok : Verified part369 (below (below (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22) 148 23) :=
  Verified.batch (n := 4208) (t := part369Word) (b := (below (below (above (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) 68 22) 148 23)) (by decide +kernel)

end
end Thomson18.Strong
