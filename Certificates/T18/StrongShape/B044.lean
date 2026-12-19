import T18.StrongShape.B040

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4828 leaf positions. -/
theorem part524_ok : Verified part524 (below (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) :=
  Verified.batch (n := 4828) (t := part524Word) (b := (below (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22)) (by decide +kernel)

end
end Thomson18.Strong
