import T18.StrongShape.B104

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4404 leaf positions. -/
theorem part644_ok : Verified part644 (above (below (below (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8) 19 22) 55 9) :=
  Verified.batch (n := 4404) (t := part644Word) (b := (above (below (below (below (below (below (below full 33 10) 69 18) 138 10) 97 8) 8 8) 19 22) 55 9)) (by decide +kernel)

end
end Thomson18.Strong
