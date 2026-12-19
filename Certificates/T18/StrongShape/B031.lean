import T18.StrongShape.B028

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4939 leaf positions. -/
theorem part857_ok : Verified part857 (above (below (below (below full 49 10) 17 22) 139 22) 33 22) :=
  Verified.batch (n := 4939) (t := part857Word) (b := (above (below (below (below full 49 10) 17 22) 139 22) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
