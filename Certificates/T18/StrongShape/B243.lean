import T18.StrongShape.B241

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3288 leaf positions. -/
theorem part889_ok : Verified part889 (below (below (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22) 87 22) :=
  Verified.batch (n := 3288) (t := part889Word) (b := (below (below (below (below (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 123 22) 108 22) 87 22)) (by decide +kernel)

end
end Thomson18.Strong
