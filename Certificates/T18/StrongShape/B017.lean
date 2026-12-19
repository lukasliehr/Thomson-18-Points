import T18.StrongShape.B013

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5000 leaf positions. -/
theorem part615_ok : Verified part615 (below (below (below (below (below full 137 13) 99 11) 17 9) 114 10) 151 22) :=
  Verified.batch (n := 5000) (t := part615Word) (b := (below (below (below (below (below full 137 13) 99 11) 17 9) 114 10) 151 22)) (by decide +kernel)

end
end Thomson18.Strong
