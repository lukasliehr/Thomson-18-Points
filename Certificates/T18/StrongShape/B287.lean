import T18.StrongShape.B282

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2933 leaf positions. -/
theorem part737_ok : Verified part737 (above (above (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23) 82 23) :=
  Verified.batch (n := 2933) (t := part737Word) (b := (above (above (below (below (below (below (below (below (below (below full 123 11) 5 9) 3 22) 20 8) 62 22) 69 22) 129 8) 22 23) 103 23) 82 23)) (by decide +kernel)

end
end Thomson18.Strong
