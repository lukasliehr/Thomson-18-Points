import T18.StrongShape.B198

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3616 leaf positions. -/
theorem part820_ok : Verified part820 (above (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9) :=
  Verified.batch (n := 3616) (t := part820Word) (b := (above (above (above (below (above (below (below (below full 87 9) 75 22) 4 23) 38 23) 62 23) 80 22) 17 23) 136 9)) (by decide +kernel)

end
end Thomson18.Strong
