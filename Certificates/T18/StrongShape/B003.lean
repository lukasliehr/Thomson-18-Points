import T18.StrongShape.B002

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5082 leaf positions. -/
theorem part743_ok : Verified part743 (above (below (below full 123 11) 5 9) 3 22) :=
  Verified.batch (n := 5082) (t := part743Word) (b := (above (below (below full 123 11) 5 9) 3 22)) (by decide +kernel)

end
end Thomson18.Strong
