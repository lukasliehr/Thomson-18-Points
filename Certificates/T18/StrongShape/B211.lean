import T18.StrongShape.B208

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3536 leaf positions. -/
theorem part622_ok : Verified part622 (below (below (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23) 45 8) :=
  Verified.batch (n := 3536) (t := part622Word) (b := (below (below (below (below (below (below (below full 17 10) 133 9) 103 8) 60 23) 49 23) 37 23) 45 8)) (by decide +kernel)

end
end Thomson18.Strong
