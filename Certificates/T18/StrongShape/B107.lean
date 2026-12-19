import T18.StrongShape.B102

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4396 leaf positions. -/
theorem part703_ok : Verified part703 (above (below (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23) 103 9) :=
  Verified.batch (n := 4396) (t := part703Word) (b := (above (below (below (below (below (below (below (below (below (below full 117 13) 48 12) 9 10) 142 10) 92 9) 133 8) 6 23) 60 7) 129 23) 103 9)) (by decide +kernel)

end
end Thomson18.Strong
