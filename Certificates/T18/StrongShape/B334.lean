import T18.StrongShape.B332

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4439 leaf positions. -/
theorem part472_ok : Verified part472 (below (below (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22) 17 22) :=
  Verified.batch (n := 2223) (t := part472Word) (b := (below (below (below (below (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 54 22) 75 22) 17 22)) (by decide +kernel)
theorem part479_ok : Verified part479 (above (above (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22) 105 22) :=
  Verified.batch (n := 2216) (t := part479Word) (b := (above (above (above (above (below (below (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 45 8) 67 22) 17 22) 22 22) 105 22)) (by decide +kernel)

end
end Thomson18.Strong
