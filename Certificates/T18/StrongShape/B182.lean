import T18.StrongShape.B177

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3820 leaf positions. -/
theorem part146_ok : Verified part146 (above (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) :=
  Verified.batch (n := 3820) (t := part146Word) (b := (above (above (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23)) (by decide +kernel)

end
end Thomson18.Strong
