import T18.StrongShape.B276

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3016 leaf positions. -/
theorem part762_ok : Verified part762 (above (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) :=
  Verified.batch (n := 3016) (t := part762Word) (b := (above (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8)) (by decide +kernel)

end
end Thomson18.Strong
