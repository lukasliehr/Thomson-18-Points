import T18.StrongShape.B108

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4346 leaf positions. -/
theorem part129_ok : Verified part129 (below (below (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22) 105 9) :=
  Verified.batch (n := 4346) (t := part129Word) (b := (below (below (below (below (below (below (below (below (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 17 23) 137 22) 147 23) 149 22) 1 22) 105 9)) (by decide +kernel)

end
end Thomson18.Strong
