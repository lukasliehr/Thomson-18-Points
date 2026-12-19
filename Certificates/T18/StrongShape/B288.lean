import T18.StrongShape.B287

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 2928 leaf positions. -/
theorem part368_ok : Verified part368 (below (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23) :=
  Verified.batch (n := 2928) (t := part368Word) (b := (below (below (above (below (below (below (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) 22 22) 143 22) 105 22) 0 22) 5 23)) (by decide +kernel)

end
end Thomson18.Strong
