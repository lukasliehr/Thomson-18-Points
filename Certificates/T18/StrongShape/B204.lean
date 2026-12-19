import T18.StrongShape.B203

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3558 leaf positions. -/
theorem part715_ok : Verified part715 (below (above (above (below (below full 34 9) 7 8) 126 10) 28 9) 46 8) :=
  Verified.batch (n := 3558) (t := part715Word) (b := (below (above (above (below (below full 34 9) 7 8) 126 10) 28 9) 46 8)) (by decide +kernel)

end
end Thomson18.Strong
