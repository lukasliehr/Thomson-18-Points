import T18.StrongShape.B229

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3399 leaf positions. -/
theorem part128_ok : Verified part128 (above (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) :=
  Verified.batch (n := 3399) (t := part128Word) (b := (above (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
