import T18.StrongShape.B279

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2967 leaf positions. -/
theorem part194_ok : Verified part194 (below (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) :=
  Verified.batch (n := 2967) (t := part194Word) (b := (below (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
