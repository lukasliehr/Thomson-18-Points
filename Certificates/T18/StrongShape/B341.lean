import T18.StrongShape.B338

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4250 leaf positions. -/
theorem part918_ok : Verified part918 (above (below (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24) 9 9) :=
  Verified.batch (n := 2130) (t := part918Word) (b := (above (below (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24) 9 9)) (by decide +kernel)
theorem part209_ok : Verified part209 (above (below (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 73 7) :=
  Verified.batch (n := 2120) (t := part209Word) (b := (above (below (below (above (below (above (below (below (below (below (below full 37 9) 104 9) 6 21) 112 8) 5 21) 102 10) 23 8) 76 9) 145 21) 10 8) 73 7)) (by decide +kernel)

end
end Thomson18.Strong
