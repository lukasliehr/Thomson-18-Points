import T18.StrongShape.B137

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4129 leaf positions. -/
theorem part533_ok : Verified part533 (below (below (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23) 150 23) :=
  Verified.batch (n := 4129) (t := part533Word) (b := (below (below (above (below (above (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 152 22) 80 22) 67 23) 150 23)) (by decide +kernel)

end
end Thomson18.Strong
