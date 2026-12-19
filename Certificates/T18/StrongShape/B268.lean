import T18.StrongShape.B264

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3128 leaf positions. -/
theorem part812_ok : Verified part812 (below (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) :=
  Verified.batch (n := 3128) (t := part812Word) (b := (below (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
