import T18.StrongShape.B057

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4737 leaf positions. -/
theorem part465_ok : Verified part465 (below (above (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10) 60 8) :=
  Verified.batch (n := 4737) (t := part465Word) (b := (below (above (below (below (below (below (below full 103 10) 94 9) 135 23) 133 9) 9 8) 126 10) 60 8)) (by decide +kernel)

end
end Thomson18.Strong
