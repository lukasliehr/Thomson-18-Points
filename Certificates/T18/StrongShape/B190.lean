import T18.StrongShape.B187

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3729 leaf positions. -/
theorem part81_ok : Verified part81 (above (above (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 81 23) :=
  Verified.batch (n := 3729) (t := part81Word) (b := (above (above (below (below (below (above full 138 22) 117 16) 117 9) 39 22) 4 23) 81 23)) (by decide +kernel)

end
end Thomson18.Strong
