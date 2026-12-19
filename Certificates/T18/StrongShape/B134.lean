import T18.StrongShape.B130

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4179 leaf positions. -/
theorem part897_ok : Verified part897 (above (above (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) :=
  Verified.batch (n := 4179) (t := part897Word) (b := (above (above (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22)) (by decide +kernel)

end
end Thomson18.Strong
