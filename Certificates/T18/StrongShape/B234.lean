import T18.StrongShape.B231

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3398 leaf positions. -/
theorem part776_ok : Verified part776 (above (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22) :=
  Verified.batch (n := 3398) (t := part776Word) (b := (above (below (below (below (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 62 22) 20 22) 113 22)) (by decide +kernel)

end
end Thomson18.Strong
