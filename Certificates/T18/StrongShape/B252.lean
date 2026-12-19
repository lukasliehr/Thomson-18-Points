import T18.StrongShape.B251

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3224 leaf positions. -/
theorem part873_ok : Verified part873 (above (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23) :=
  Verified.batch (n := 3224) (t := part873Word) (b := (above (below (below (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 69 8) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
