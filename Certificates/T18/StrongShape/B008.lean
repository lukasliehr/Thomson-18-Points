import T18.StrongShape.B003

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5064 leaf positions. -/
theorem part573_ok : Verified part573 (above (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8) :=
  Verified.batch (n := 5064) (t := part573Word) (b := (above (below (below (below (below full 149 9) 9 9) 144 8) 115 22) 82 8)) (by decide +kernel)

end
end Thomson18.Strong
