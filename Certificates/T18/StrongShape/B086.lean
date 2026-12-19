import T18.StrongShape.B081

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4568 leaf positions. -/
theorem part267_ok : Verified part267 (below (above (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23) 138 22) :=
  Verified.batch (n := 4568) (t := part267Word) (b := (below (above (below (below (above (below (below (below (below (below (below full 125 10) 117 10) 91 9) 73 9) 81 9) 93 22) 39 23) 151 23) 4 23) 37 23) 138 22)) (by decide +kernel)

end
end Thomson18.Strong
