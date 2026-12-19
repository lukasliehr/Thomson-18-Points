import T18.StrongShape.B240

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3285 leaf positions. -/
theorem part413_ok : Verified part413 (below (above (above full 129 9) 105 22) 3 22) :=
  Verified.batch (n := 3285) (t := part413Word) (b := (below (above (above full 129 9) 105 22) 3 22)) (by decide +kernel)

end
end Thomson18.Strong
