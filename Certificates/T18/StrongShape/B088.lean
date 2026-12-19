import T18.StrongShape.B084

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4551 leaf positions. -/
theorem part45_ok : Verified part45 (below (below (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22) 113 22) :=
  Verified.batch (n := 4551) (t := part45Word) (b := (below (below (below (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) 75 22) 113 22)) (by decide +kernel)

end
end Thomson18.Strong
