import T18.StrongShape.B271

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3056 leaf positions. -/
theorem part603_ok : Verified part603 (above (below full 20 22) 22 22) :=
  Verified.batch (n := 3056) (t := part603Word) (b := (above (below full 20 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
