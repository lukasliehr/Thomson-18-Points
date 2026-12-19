import T18.StrongShape.B286

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2924 leaf positions. -/
theorem part921_ok : Verified part921 (above (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8) :=
  Verified.batch (n := 2924) (t := part921Word) (b := (above (above (below (below (below full 126 9) 18 21) 92 8) 11 8) 142 8)) (by decide +kernel)

end
end Thomson18.Strong
