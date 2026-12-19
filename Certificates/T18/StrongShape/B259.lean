import T18.StrongShape.B256

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3198 leaf positions. -/
theorem part738_ok : Verified part738 (above (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) :=
  Verified.batch (n := 3198) (t := part738Word) (b := (above (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23)) (by decide +kernel)

end
end Thomson18.Strong
