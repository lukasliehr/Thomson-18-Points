import T18.StrongShape.B036

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4870 leaf positions. -/
theorem part0_ok : Verified part0 full :=
  Verified.batch (n := 4870) (t := part0Word) (b := full) (by decide +kernel)

end
end Thomson18.Strong
