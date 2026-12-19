import T18.StrongShape.B163

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3952 leaf positions. -/
theorem part32_ok : Verified part32 (above (below (below (below full 17 12) 21 22) 19 22) 48 22) :=
  Verified.batch (n := 3952) (t := part32Word) (b := (above (below (below (below full 17 12) 21 22) 19 22) 48 22)) (by decide +kernel)

end
end Thomson18.Strong
