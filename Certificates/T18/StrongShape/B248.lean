import T18.StrongShape.B244

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3262 leaf positions. -/
theorem part756_ok : Verified part756 (below (above (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23) 39 23) :=
  Verified.batch (n := 3262) (t := part756Word) (b := (below (above (above (below (above (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 152 23) 68 23) 133 23) 39 23)) (by decide +kernel)

end
end Thomson18.Strong
