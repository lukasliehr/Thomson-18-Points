import T18.StrongShape.B153

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4021 leaf positions. -/
theorem part667_ok : Verified part667 (above (below (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8) 17 23) :=
  Verified.batch (n := 4021) (t := part667Word) (b := (above (below (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
