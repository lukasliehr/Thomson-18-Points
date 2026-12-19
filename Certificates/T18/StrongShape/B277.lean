import T18.StrongShape.B274

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3029 leaf positions. -/
theorem part90_ok : Verified part90 (below (below (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22) 133 23) :=
  Verified.batch (n := 3029) (t := part90Word) (b := (below (below (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
