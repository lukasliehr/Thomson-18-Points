import T18.StrongShape.B008

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5062 leaf positions. -/
theorem part10_ok : Verified part10 (above full 75 22) :=
  Verified.batch (n := 5062) (t := part10Word) (b := (above full 75 22)) (by decide +kernel)

end
end Thomson18.Strong
