import T18.StrongShape.B375

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5579 leaf positions. -/
theorem part335_ok : Verified part335 (above (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23) :=
  Verified.batch (n := 1398) (t := part335Word) (b := (above (below (above (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 22 23) 92 23)) (by decide +kernel)
theorem part143_ok : Verified part143 (above (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23) :=
  Verified.batch (n := 1398) (t := part143Word) (b := (above (below (above (below (below (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 152 23) 133 23) 136 23) 147 23)) (by decide +kernel)
theorem part275_ok : Verified part275 (above (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22) :=
  Verified.batch (n := 1396) (t := part275Word) (b := (above (below (below (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 138 22)) (by decide +kernel)
theorem part434_ok : Verified part434 (above (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) :=
  Verified.batch (n := 1387) (t := part434Word) (b := (above (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23)) (by decide +kernel)

end
end Thomson18.Strong
