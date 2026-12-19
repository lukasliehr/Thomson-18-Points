import T18.StrongShape.B296

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2872 leaf positions. -/
theorem part91_ok : Verified part91 (above (below (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22) 133 23) :=
  Verified.batch (n := 2872) (t := part91Word) (b := (above (below (below (below (below (above (below (below (below (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) 152 23) 143 22) 37 23) 147 23) 1 22) 48 23) 33 22) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
