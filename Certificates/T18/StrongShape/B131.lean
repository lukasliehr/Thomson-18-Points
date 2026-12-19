import T18.StrongShape.B128

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4202 leaf positions. -/
theorem part544_ok : Verified part544 (above (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23) :=
  Verified.batch (n := 4202) (t := part544Word) (b := (above (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23)) (by decide +kernel)

end
end Thomson18.Strong
