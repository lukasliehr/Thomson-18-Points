import T18.StrongShape.B258

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3185 leaf positions. -/
theorem part876_ok : Verified part876 (above (below (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 4 22) :=
  Verified.batch (n := 3185) (t := part876Word) (b := (above (below (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
