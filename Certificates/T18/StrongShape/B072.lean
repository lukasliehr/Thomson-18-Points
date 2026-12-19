import T18.StrongShape.B070

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4669 leaf positions. -/
theorem part591_ok : Verified part591 (below (below (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22) 92 22) :=
  Verified.batch (n := 4669) (t := part591Word) (b := (below (below (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22) 92 22)) (by decide +kernel)

end
end Thomson18.Strong
