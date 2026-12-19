import T18.StrongShape.B147

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4042 leaf positions. -/
theorem part36_ok : Verified part36 (above (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23) :=
  Verified.batch (n := 4042) (t := part36Word) (b := (above (below (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 54 23)) (by decide +kernel)

end
end Thomson18.Strong
