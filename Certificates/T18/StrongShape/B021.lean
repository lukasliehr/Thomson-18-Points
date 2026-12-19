import T18.StrongShape.B019

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4989 leaf positions. -/
theorem part416_ok : Verified part416 (below (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22) 141 22) 150 22) :=
  Verified.batch (n := 4989) (t := part416Word) (b := (below (below (below (below (above (below (below (below (below (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 62 23) 136 23) 108 23) 117 22) 152 22) 141 22) 150 22)) (by decide +kernel)

end
end Thomson18.Strong
