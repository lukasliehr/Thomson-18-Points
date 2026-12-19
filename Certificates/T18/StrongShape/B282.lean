import T18.StrongShape.B281

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2982 leaf positions. -/
theorem part639_ok : Verified part639 (above (below (below (below full 20 11) 49 10) 81 9) 103 9) :=
  Verified.batch (n := 2982) (t := part639Word) (b := (above (below (below (below full 20 11) 49 10) 81 9) 103 9)) (by decide +kernel)

end
end Thomson18.Strong
