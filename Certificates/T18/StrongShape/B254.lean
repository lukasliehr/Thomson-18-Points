import T18.StrongShape.B249

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3220 leaf positions. -/
theorem part454_ok : Verified part454 (below (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23) :=
  Verified.batch (n := 3220) (t := part454Word) (b := (below (below (below (above (below (below (below full 98 10) 44 9) 87 9) 75 22) 123 22) 20 22) 79 23)) (by decide +kernel)

end
end Thomson18.Strong
