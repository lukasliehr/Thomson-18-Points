import T18.StrongShape.B018

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4989 leaf positions. -/
theorem part307_ok : Verified part307 (below (below (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22) 69 22) :=
  Verified.batch (n := 4989) (t := part307Word) (b := (below (below (below (above (below (below (above (below (below (below (below full 123 17) 123 9) 62 22) 129 9) 82 22) 0 22) 138 22) 20 22) 136 23) 3 22) 69 22)) (by decide +kernel)

end
end Thomson18.Strong
