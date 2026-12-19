import T18.StrongShape.B201

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3552 leaf positions. -/
theorem part392_ok : Verified part392 (above (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) :=
  Verified.batch (n := 3552) (t := part392Word) (b := (above (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23)) (by decide +kernel)

end
end Thomson18.Strong
