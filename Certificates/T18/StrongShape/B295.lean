import T18.StrongShape.B291

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2885 leaf positions. -/
theorem part48_ok : Verified part48 (above (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22) :=
  Verified.batch (n := 2885) (t := part48Word) (b := (above (below (below (below (below (below full 131 17) 29 10) 6 9) 87 9) 17 9) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
