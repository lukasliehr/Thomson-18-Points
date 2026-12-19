import T18.StrongShape.B034

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4871 leaf positions. -/
theorem part277_ok : Verified part277 (above (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) :=
  Verified.batch (n := 4871) (t := part277Word) (b := (above (above (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23)) (by decide +kernel)

end
end Thomson18.Strong
