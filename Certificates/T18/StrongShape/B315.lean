import T18.StrongShape.B312

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5119 leaf positions. -/
theorem part780_ok : Verified part780 (above (below (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22) 151 23) :=
  Verified.batch (n := 2564) (t := part780Word) (b := (above (below (below (below (below (below (below (below (below (below (below (below (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 62 22) 136 9) 39 23) 131 23) 122 8) 20 22) 93 23) 6 8) 81 22) 1 22) 151 23)) (by decide +kernel)
theorem part432_ok : Verified part432 (below (above (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23) 136 23) :=
  Verified.batch (n := 2555) (t := part432Word) (b := (below (above (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
