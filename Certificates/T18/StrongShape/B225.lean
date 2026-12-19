import T18.StrongShape.B222

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3435 leaf positions. -/
theorem part861_ok : Verified part861 (above (above (above (below (below full 49 10) 17 22) 139 22) 33 23) 22 23) :=
  Verified.batch (n := 3435) (t := part861Word) (b := (above (above (above (below (below full 49 10) 17 22) 139 22) 33 23) 22 23)) (by decide +kernel)

end
end Thomson18.Strong
