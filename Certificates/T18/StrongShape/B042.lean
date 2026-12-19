import T18.StrongShape.B039

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4841 leaf positions. -/
theorem part858_ok : Verified part858 (below (below (above (below (below full 49 10) 17 22) 139 22) 33 23) 39 23) :=
  Verified.batch (n := 4841) (t := part858Word) (b := (below (below (above (below (below full 49 10) 17 22) 139 22) 33 23) 39 23)) (by decide +kernel)

end
end Thomson18.Strong
