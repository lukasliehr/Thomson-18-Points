import T18.StrongShape.B368

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4674 leaf positions. -/
theorem part245_ok : Verified part245 (above (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23) :=
  Verified.batch (n := 1560) (t := part245Word) (b := (above (below (below (above (below (below (below (below (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 59 8) 112 23) 138 22) 37 23) 4 23) 143 23) 151 23)) (by decide +kernel)
theorem part148_ok : Verified part148 (below (below (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23) 113 23) :=
  Verified.batch (n := 1558) (t := part148Word) (b := (below (below (below (below (above (below (below (below (below (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 10) 142 10) 149 22) 37 23) 4 22) 152 22) 17 23) 113 23)) (by decide +kernel)
theorem part589_ok : Verified part589 (above (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22) :=
  Verified.batch (n := 1556) (t := part589Word) (b := (above (above (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 38 22)) (by decide +kernel)

end
end Thomson18.Strong
