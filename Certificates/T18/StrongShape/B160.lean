import T18.StrongShape.B157

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4002 leaf positions. -/
theorem part384_ok : Verified part384 (above (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22) :=
  Verified.batch (n := 4002) (t := part384Word) (b := (above (above (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 0 22)) (by decide +kernel)

end
end Thomson18.Strong
