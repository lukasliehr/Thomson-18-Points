import T18.StrongShape.B011

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5036 leaf positions. -/
theorem part810_ok : Verified part810 (below (below (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 20 22) :=
  Verified.batch (n := 5036) (t := part810Word) (b := (below (below (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 20 22)) (by decide +kernel)

end
end Thomson18.Strong
