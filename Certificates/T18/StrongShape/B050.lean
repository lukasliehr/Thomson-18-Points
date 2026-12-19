import T18.StrongShape.B045

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4798 leaf positions. -/
theorem part586_ok : Verified part586 (above (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) :=
  Verified.batch (n := 4798) (t := part586Word) (b := (above (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
