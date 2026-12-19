import T18.StrongShape.B120

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4243 leaf positions. -/
theorem part509_ok : Verified part509 (above (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23) :=
  Verified.batch (n := 4243) (t := part509Word) (b := (above (below (above (above (below (below full 108 10) 131 22) 20 22) 80 22) 22 22) 146 23)) (by decide +kernel)

end
end Thomson18.Strong
