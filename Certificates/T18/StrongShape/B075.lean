import T18.StrongShape.B073

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4652 leaf positions. -/
theorem part500_ok : Verified part500 (above (below (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) :=
  Verified.batch (n := 4652) (t := part500Word) (b := (above (below (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
