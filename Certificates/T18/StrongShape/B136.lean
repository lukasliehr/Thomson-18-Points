import T18.StrongShape.B134

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4174 leaf positions. -/
theorem part339_ok : Verified part339 (below (below (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22) 22 22) :=
  Verified.batch (n := 4174) (t := part339Word) (b := (below (below (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
