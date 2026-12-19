import T18.StrongShape.B092

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4518 leaf positions. -/
theorem part200_ok : Verified part200 (above (below (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21) 102 10) :=
  Verified.batch (n := 4518) (t := part200Word) (b := (above (below (below (below (below (below full 59 9) 37 10) 117 9) 8 22) 73 21) 102 10)) (by decide +kernel)

end
end Thomson18.Strong
