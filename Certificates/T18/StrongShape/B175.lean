import T18.StrongShape.B171

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3891 leaf positions. -/
theorem part850_ok : Verified part850 (above (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9) :=
  Verified.batch (n := 3891) (t := part850Word) (b := (above (above (below (below (above (below full 87 9) 75 22) 38 23) 115 13) 80 23) 136 9)) (by decide +kernel)

end
end Thomson18.Strong
