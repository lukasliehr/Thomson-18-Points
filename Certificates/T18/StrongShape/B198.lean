import T18.StrongShape.B197

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3658 leaf positions. -/
theorem part314_ok : Verified part314 (below (above (below (below full 123 17) 123 9) 62 22) 20 22) :=
  Verified.batch (n := 3658) (t := part314Word) (b := (below (above (below (below full 123 17) 123 9) 62 22) 20 22)) (by decide +kernel)

end
end Thomson18.Strong
