import T18.StrongShape.B290

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2893 leaf positions. -/
theorem part716_ok : Verified part716 (above (above (above (below (below full 34 9) 7 8) 126 10) 28 9) 46 8) :=
  Verified.batch (n := 2893) (t := part716Word) (b := (above (above (above (below (below full 34 9) 7 8) 126 10) 28 9) 46 8)) (by decide +kernel)

end
end Thomson18.Strong
