import T18.StrongShape.B238

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3316 leaf positions. -/
theorem part856_ok : Verified part856 (below (below (below (below full 49 10) 17 22) 139 22) 33 22) :=
  Verified.batch (n := 3316) (t := part856Word) (b := (below (below (below (below full 49 10) 17 22) 139 22) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
