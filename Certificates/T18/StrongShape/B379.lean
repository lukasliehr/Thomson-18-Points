import T18.StrongShape.B376

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5497 leaf positions. -/
theorem part59_ok : Verified part59 (above (below (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 17 23) :=
  Verified.batch (n := 1385) (t := part59Word) (b := (above (below (above (below (below (below (below (below (below full 138 22) 117 13) 39 23) 4 22) 73 8) 125 10) 37 23) 141 23) 17 23)) (by decide +kernel)
theorem part666_ok : Verified part666 (below (below (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8) 17 23) :=
  Verified.batch (n := 1373) (t := part666Word) (b := (below (below (above (below (below (above (below (below full 122 12) 39 22) 80 22) 69 9) 1 23) 136 22) 115 8) 17 23)) (by decide +kernel)
theorem part565_ok : Verified part565 (above (below (below full 143 22) 118 11) 92 9) :=
  Verified.batch (n := 1373) (t := part565Word) (b := (above (below (below full 143 22) 118 11) 92 9)) (by decide +kernel)
theorem part506_ok : Verified part506 (above (above (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 149 22) :=
  Verified.batch (n := 1366) (t := part506Word) (b := (above (above (above (below (below (below (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) 152 22) 45 8) 105 23) 17 22) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
