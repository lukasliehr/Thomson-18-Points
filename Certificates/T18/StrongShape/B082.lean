import T18.StrongShape.B080

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4601 leaf positions. -/
theorem part278_ok : Verified part278 (below (above (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) :=
  Verified.batch (n := 4601) (t := part278Word) (b := (below (above (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22)) (by decide +kernel)

end
end Thomson18.Strong
