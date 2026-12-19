import T18.StrongShape.B086

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4542 leaf positions. -/
theorem part27_ok : Verified part27 full :=
  Verified.batch (n := 4542) (t := part27Word) (b := full) (by decide +kernel)

end
end Thomson18.Strong
