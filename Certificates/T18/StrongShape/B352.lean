import T18.StrongShape.B350

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3913 leaf positions. -/
theorem part502_ok : Verified part502 (below (above (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 117 23) :=
  Verified.batch (n := 1962) (t := part502Word) (b := (below (above (below (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 117 23)) (by decide +kernel)
theorem part192_ok : Verified part192 (above (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23) :=
  Verified.batch (n := 1951) (t := part192Word) (b := (above (above (below (above (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 37 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
