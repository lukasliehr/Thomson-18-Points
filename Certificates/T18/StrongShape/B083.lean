import T18.StrongShape.B079

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4599 leaf positions. -/
theorem part747_ok : Verified part747 (below (below (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8) 152 23) :=
  Verified.batch (n := 4599) (t := part747Word) (b := (below (below (above (below (below (below (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) 1 23) 133 23) 142 8) 152 23)) (by decide +kernel)

end
end Thomson18.Strong
