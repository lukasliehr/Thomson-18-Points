import T18.StrongShape.B029

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4941 leaf positions. -/
theorem part100_ok : Verified part100 (above (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23) :=
  Verified.batch (n := 4941) (t := part100Word) (b := (above (below (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 149 23)) (by decide +kernel)

end
end Thomson18.Strong
