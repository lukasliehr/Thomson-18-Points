import T18.StrongShape.B294

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5654 leaf positions. -/
theorem part230_ok : Verified part230 (above (below (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22) 17 23) :=
  Verified.batch (n := 2831) (t := part230Word) (b := (above (below (below (below (below (above (below (below full 108 9) 131 9) 20 22) 75 22) 22 22) 117 22) 146 22) 17 23)) (by decide +kernel)
theorem part326_ok : Verified part326 (above (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22) :=
  Verified.batch (n := 2823) (t := part326Word) (b := (above (below (below (below (below full 87 11) 115 10) 136 9) 131 10) 75 22)) (by decide +kernel)

end
end Thomson18.Strong
