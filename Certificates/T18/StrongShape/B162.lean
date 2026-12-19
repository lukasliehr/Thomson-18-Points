import T18.StrongShape.B160

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3985 leaf positions. -/
theorem part917_ok : Verified part917 (below (below (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24) 9 9) :=
  Verified.batch (n := 3985) (t := part917Word) (b := (below (below (below (below (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) 135 22) 5 24) 9 9)) (by decide +kernel)

end
end Thomson18.Strong
