import T18.StrongShape.B164

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3959 leaf positions. -/
theorem part869_ok : Verified part869 (above (below (below (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23) 38 22) 144 22) :=
  Verified.batch (n := 3959) (t := part869Word) (b := (above (below (below (below (below (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) 1 22) 151 23) 38 22) 144 22)) (by decide +kernel)

end
end Thomson18.Strong
