import T18.StrongShape.B292

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2881 leaf positions. -/
theorem part496_ok : Verified part496 (above (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) :=
  Verified.batch (n := 2881) (t := part496Word) (b := (above (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23)) (by decide +kernel)

end
end Thomson18.Strong
