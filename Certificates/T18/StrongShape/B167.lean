import T18.StrongShape.B162

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3943 leaf positions. -/
theorem part156_ok : Verified part156 (below (below (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9) 149 22) :=
  Verified.batch (n := 3943) (t := part156Word) (b := (below (below (above (above (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 1 22) 9 9) 149 22)) (by decide +kernel)

end
end Thomson18.Strong
