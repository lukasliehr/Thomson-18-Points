import T18.StrongShape.B189

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3711 leaf positions. -/
theorem part155_ok : Verified part155 (above (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) :=
  Verified.batch (n := 3711) (t := part155Word) (b := (above (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10)) (by decide +kernel)

end
end Thomson18.Strong
