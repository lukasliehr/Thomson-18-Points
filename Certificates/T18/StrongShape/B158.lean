import T18.StrongShape.B155

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4016 leaf positions. -/
theorem part742_ok : Verified part742 (above (below (below (below full 123 11) 5 9) 3 22) 20 8) :=
  Verified.batch (n := 4016) (t := part742Word) (b := (above (below (below (below full 123 11) 5 9) 3 22) 20 8)) (by decide +kernel)

end
end Thomson18.Strong
