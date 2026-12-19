import T18.StrongShape.B369

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4637 leaf positions. -/
theorem part139_ok : Verified part139 (above (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9) :=
  Verified.batch (n := 1547) (t := part139Word) (b := (above (below (below (below (below (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) 1 22) 17 23) 137 22) 105 9)) (by decide +kernel)
theorem part746_ok : Verified part746 (below (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) :=
  Verified.batch (n := 1546) (t := part746Word) (b := (below (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23)) (by decide +kernel)
theorem part520_ok : Verified part520 (below (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22) :=
  Verified.batch (n := 1544) (t := part520Word) (b := (below (below (below (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 45 8) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
