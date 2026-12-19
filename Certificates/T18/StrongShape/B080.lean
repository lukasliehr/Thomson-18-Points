import T18.StrongShape.B076

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4624 leaf positions. -/
theorem part525_ok : Verified part525 (below (below (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8) 105 22) :=
  Verified.batch (n := 4624) (t := part525Word) (b := (below (below (below (above (below (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 117 22) 152 22) 45 8) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
