import T18.StrongShape.B069

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4661 leaf positions. -/
theorem part334_ok : Verified part334 (above (below (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23) 105 23) :=
  Verified.batch (n := 4661) (t := part334Word) (b := (above (below (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
