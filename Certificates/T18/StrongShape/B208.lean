import T18.StrongShape.B205

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3543 leaf positions. -/
theorem part684_ok : Verified part684 (below (below (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22) 148 8) :=
  Verified.batch (n := 3543) (t := part684Word) (b := (below (below (below (below (above (below (below full 7 9) 88 8) 141 9) 129 8) 67 24) 121 22) 148 8)) (by decide +kernel)

end
end Thomson18.Strong
