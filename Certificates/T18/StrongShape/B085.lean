import T18.StrongShape.B083

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4571 leaf positions. -/
theorem part410_ok : Verified part410 (above (above (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22) 82 23) :=
  Verified.batch (n := 4571) (t := part410Word) (b := (above (above (above (above (above (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 67 22) 82 23)) (by decide +kernel)

end
end Thomson18.Strong
