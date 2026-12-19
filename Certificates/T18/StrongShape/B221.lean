import T18.StrongShape.B216

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3457 leaf positions. -/
theorem part167_ok : Verified part167 (above (below (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23) 133 23) :=
  Verified.batch (n := 3457) (t := part167Word) (b := (above (below (below (below (above (below (above (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 22) 48 23) 17 23) 1 22) 152 23) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
