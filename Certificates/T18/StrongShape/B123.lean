import T18.StrongShape.B122

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4282 leaf positions. -/
theorem part58_ok : Verified part58 (below (below (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 17 23) :=
  Verified.batch (n := 4282) (t := part58Word) (b := (below (below (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
