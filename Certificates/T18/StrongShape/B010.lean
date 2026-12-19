import T18.StrongShape.B007

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5058 leaf positions. -/
theorem part37_ok : Verified part37 (below (above (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 152 23) :=
  Verified.batch (n := 5058) (t := part37Word) (b := (below (above (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
