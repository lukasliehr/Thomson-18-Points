import T18.StrongShape.B000

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5076 leaf positions. -/
theorem part631_ok : Verified part631 (above (below (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8) 137 9) :=
  Verified.batch (n := 5076) (t := part631Word) (b := (above (below (below (below (below (below full 10 9) 146 9) 118 8) 48 8) 133 8) 137 9)) (by decide +kernel)

end
end Thomson18.Strong
