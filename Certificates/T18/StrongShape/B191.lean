import T18.StrongShape.B188

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3714 leaf positions. -/
theorem part280_ok : Verified part280 (above (below (below (below full 125 10) 117 10) 91 9) 73 9) :=
  Verified.batch (n := 3714) (t := part280Word) (b := (above (below (below (below full 125 10) 117 10) 91 9) 73 9)) (by decide +kernel)

end
end Thomson18.Strong
