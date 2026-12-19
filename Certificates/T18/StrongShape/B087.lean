import T18.StrongShape.B085

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4551 leaf positions. -/
theorem part376_ok : Verified part376 (below (below (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23) 0 23) :=
  Verified.batch (n := 4551) (t := part376Word) (b := (below (below (above (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 143 23) 0 23)) (by decide +kernel)

end
end Thomson18.Strong
