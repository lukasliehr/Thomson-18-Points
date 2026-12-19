import T18.StrongShape.B248

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3241 leaf positions. -/
theorem part827_ok : Verified part827 (below (below (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23) 117 23) :=
  Verified.batch (n := 3241) (t := part827Word) (b := (below (below (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23) 117 23)) (by decide +kernel)

end
end Thomson18.Strong
