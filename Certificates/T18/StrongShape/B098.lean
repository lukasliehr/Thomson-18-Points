import T18.StrongShape.B094

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4482 leaf positions. -/
theorem part385_ok : Verified part385 (below (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) :=
  Verified.batch (n := 4482) (t := part385Word) (b := (below (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
