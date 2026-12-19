import T18.StrongShape.B049

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4788 leaf positions. -/
theorem part587_ok : Verified part587 (below (below (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22) 75 22) :=
  Verified.batch (n := 4788) (t := part587Word) (b := (below (below (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
