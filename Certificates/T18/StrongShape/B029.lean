import T18.StrongShape.B024

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4946 leaf positions. -/
theorem part693_ok : Verified part693 (above (above (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9) 76 9) :=
  Verified.batch (n := 4946) (t := part693Word) (b := (above (above (below (below (below (below (below (below (below (below full 117 14) 23 8) 37 8) 5 21) 112 8) 104 8) 97 21) 73 21) 102 9) 76 9)) (by decide +kernel)

end
end Thomson18.Strong
