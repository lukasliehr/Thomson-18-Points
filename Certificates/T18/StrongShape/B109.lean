import T18.StrongShape.B107

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4374 leaf positions. -/
theorem part582_ok : Verified part582 (above (below (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23) :=
  Verified.batch (n := 4374) (t := part582Word) (b := (above (below (below (below (below (above (below (below (below full 122 10) 69 10) 39 22) 136 22) 92 22) 75 22) 38 22) 117 23) 144 23)) (by decide +kernel)

end
end Thomson18.Strong
