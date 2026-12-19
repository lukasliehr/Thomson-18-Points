import T18.StrongShape.B236

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3368 leaf positions. -/
theorem part922_ok : Verified part922 (above (below (below full 126 9) 18 21) 92 8) :=
  Verified.batch (n := 3368) (t := part922Word) (b := (above (below (below full 126 9) 18 21) 92 8)) (by decide +kernel)

end
end Thomson18.Strong
