import T18.StrongShape.B020

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4987 leaf positions. -/
theorem part764_ok : Verified part764 (above (below (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 113 23) :=
  Verified.batch (n := 4987) (t := part764Word) (b := (above (below (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
