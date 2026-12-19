import T18.StrongShape.B243

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3278 leaf positions. -/
theorem part412_ok : Verified part412 (below (above full 129 9) 105 22) :=
  Verified.batch (n := 3278) (t := part412Word) (b := (below (above full 129 9) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
