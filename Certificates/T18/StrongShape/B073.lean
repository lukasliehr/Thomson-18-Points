import T18.StrongShape.B071

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4667 leaf positions. -/
theorem part721_ok : Verified part721 (above (above (below full 49 22) 44 10) 29 9) :=
  Verified.batch (n := 4667) (t := part721Word) (b := (above (above (below full 49 22) 44 10) 29 9)) (by decide +kernel)

end
end Thomson18.Strong
