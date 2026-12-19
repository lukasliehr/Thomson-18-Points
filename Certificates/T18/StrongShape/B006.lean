import T18.StrongShape.B004

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5075 leaf positions. -/
theorem part69_ok : Verified part69 (above (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23) :=
  Verified.batch (n := 5075) (t := part69Word) (b := (above (above (below (below (below full 138 22) 117 13) 39 23) 4 22) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
