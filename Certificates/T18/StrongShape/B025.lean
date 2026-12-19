import T18.StrongShape.B021

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4972 leaf positions. -/
theorem part898_ok : Verified part898 (below (below (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21) 92 22) :=
  Verified.batch (n := 4972) (t := part898Word) (b := (below (below (below (below (below (below (below (below (below (above (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 114 22) 4 22) 20 22) 151 22) 38 22) 108 21) 92 22)) (by decide +kernel)

end
end Thomson18.Strong
