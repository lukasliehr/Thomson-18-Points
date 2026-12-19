import T18.StrongShape.B025

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4955 leaf positions. -/
theorem part906_ok : Verified part906 (below (below (below (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23) 108 22) 87 22) :=
  Verified.batch (n := 4955) (t := part906Word) (b := (below (below (below (below (above (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 117 23) 92 23) 108 22) 87 22)) (by decide +kernel)

end
end Thomson18.Strong
