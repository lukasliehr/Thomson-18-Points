import T18.StrongShape.B112

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4329 leaf positions. -/
theorem part119_ok : Verified part119 (above (below (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23) 133 23) :=
  Verified.batch (n := 4329) (t := part119Word) (b := (above (below (below (below (below (below (below (below (below (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) 1 22) 17 23) 152 23) 3 22) 105 9) 62 23) 122 23) 133 23)) (by decide +kernel)

end
end Thomson18.Strong
