import T18.StrongShape.B114

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4308 leaf positions. -/
theorem part537_ok : Verified part537 (above (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) :=
  Verified.batch (n := 4308) (t := part537Word) (b := (above (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
