import T18.StrongShape.B124

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4232 leaf positions. -/
theorem part720_ok : Verified part720 (below (above (below full 49 22) 44 10) 29 9) :=
  Verified.batch (n := 4232) (t := part720Word) (b := (below (above (below full 49 22) 44 10) 29 9)) (by decide +kernel)

end
end Thomson18.Strong
