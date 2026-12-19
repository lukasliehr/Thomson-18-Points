import T18.StrongShape.B298

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5559 leaf positions. -/
theorem part120_ok : Verified part120 (above (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23) :=
  Verified.batch (n := 2782) (t := part120Word) (b := (above (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23)) (by decide +kernel)
theorem part504_ok : Verified part504 (below (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) :=
  Verified.batch (n := 2777) (t := part504Word) (b := (below (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
