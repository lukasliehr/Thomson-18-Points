import T18.StrongShape.B266

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3149 leaf positions. -/
theorem part602_ok : Verified part602 (below (below full 20 22) 22 22) :=
  Verified.batch (n := 3149) (t := part602Word) (b := (below (below full 20 22) 22 22)) (by decide +kernel)

end
end Thomson18.Strong
