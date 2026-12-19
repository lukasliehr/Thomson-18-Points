import T18.StrongShape.B096

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4471 leaf positions. -/
theorem part578_ok : Verified part578 (below (below (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) :=
  Verified.batch (n := 4471) (t := part578Word) (b := (below (below (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22)) (by decide +kernel)

end
end Thomson18.Strong
