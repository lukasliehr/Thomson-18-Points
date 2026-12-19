import T18.StrongShape.B247

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3227 leaf positions. -/
theorem part331_ok : Verified part331 (below (below (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 146 22) :=
  Verified.batch (n := 3227) (t := part331Word) (b := (below (below (below (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 146 22)) (by decide +kernel)

end
end Thomson18.Strong
