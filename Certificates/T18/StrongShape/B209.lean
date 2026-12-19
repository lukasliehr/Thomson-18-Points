import T18.StrongShape.B206

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 3542 leaf positions. -/
theorem part828_ok : Verified part828 (above (below (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23) 117 23) :=
  Verified.batch (n := 3542) (t := part828Word) (b := (above (below (below (below (below (below (below (above (below (above (below (below full 87 9) 75 22) 4 23) 115 14) 80 22) 6 9) 62 22) 20 22) 38 23) 39 23) 113 23) 117 23)) (by decide +kernel)

end
end Thomson18.Strong
