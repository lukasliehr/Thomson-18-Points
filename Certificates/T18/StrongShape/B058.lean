import T18.StrongShape.B056

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4773 leaf positions. -/
theorem part741_ok : Verified part741 (above (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) :=
  Verified.batch (n := 4773) (t := part741Word) (b := (above (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
