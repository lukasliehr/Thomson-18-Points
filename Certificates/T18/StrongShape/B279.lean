import T18.StrongShape.B278

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3016 leaf positions. -/
theorem part760_ok : Verified part760 (above (above (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23) :=
  Verified.batch (n := 3016) (t := part760Word) (b := (above (above (below (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) 149 23) 113 23)) (by decide +kernel)

end
end Thomson18.Strong
