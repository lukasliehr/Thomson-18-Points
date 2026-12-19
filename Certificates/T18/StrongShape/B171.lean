import T18.StrongShape.B170

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3922 leaf positions. -/
theorem part862_ok : Verified part862 (above (below full 49 10) 17 22) :=
  Verified.batch (n := 3922) (t := part862Word) (b := (above (below full 49 10) 17 22)) (by decide +kernel)

end
end Thomson18.Strong
