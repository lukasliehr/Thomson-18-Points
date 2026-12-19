import T18.StrongShape.B066

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4674 leaf positions. -/
theorem part672_ok : Verified part672 (below (above (above (below full 122 12) 39 22) 136 22) 115 8) :=
  Verified.batch (n := 4674) (t := part672Word) (b := (below (above (above (below full 122 12) 39 22) 136 22) 115 8)) (by decide +kernel)

end
end Thomson18.Strong
