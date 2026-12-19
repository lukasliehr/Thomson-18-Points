import T18.StrongShape.B285

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2922 leaf positions. -/
theorem part635_ok : Verified part635 (above (below full 10 9) 146 9) :=
  Verified.batch (n := 2922) (t := part635Word) (b := (above (below full 10 9) 146 9)) (by decide +kernel)

end
end Thomson18.Strong
