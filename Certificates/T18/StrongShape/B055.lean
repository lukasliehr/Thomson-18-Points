import T18.StrongShape.B053

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4781 leaf positions. -/
theorem part882_ok : Verified part882 (below (above (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 4 22) :=
  Verified.batch (n := 4781) (t := part882Word) (b := (below (above (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
