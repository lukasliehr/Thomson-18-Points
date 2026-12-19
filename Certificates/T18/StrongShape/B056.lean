import T18.StrongShape.B052

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4779 leaf positions. -/
theorem part651_ok : Verified part651 (below (below (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9) :=
  Verified.batch (n := 4779) (t := part651Word) (b := (below (below (below (below (below full 103 9) 17 9) 133 9) 40 9) 45 9)) (by decide +kernel)

end
end Thomson18.Strong
