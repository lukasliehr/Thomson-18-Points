import T18.StrongShape.B043

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4817 leaf positions. -/
theorem part316_ok : Verified part316 (below (below (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9) 0 22) :=
  Verified.batch (n := 4817) (t := part316Word) (b := (below (below (above (above (above (below (below full 123 17) 123 9) 62 22) 20 22) 67 22) 129 9) 0 22)) (by decide +kernel)

end
end Thomson18.Strong
