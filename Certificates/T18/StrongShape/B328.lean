import T18.StrongShape.B326

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4599 leaf positions. -/
theorem part685_ok : Verified part685 (above (below (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22) 148 8) :=
  Verified.batch (n := 2301) (t := part685Word) (b := (above (below (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22) 148 8)) (by decide +kernel)
theorem part332_ok : Verified part332 (above (below (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 146 22) :=
  Verified.batch (n := 2298) (t := part332Word) (b := (above (below (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 146 22)) (by decide +kernel)

end
end Thomson18.Strong
