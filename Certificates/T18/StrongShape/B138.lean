import T18.StrongShape.B136

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4146 leaf positions. -/
theorem part763_ok : Verified part763 (below (below (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 113 23) :=
  Verified.batch (n := 4146) (t := part763Word) (b := (below (below (below (above (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
