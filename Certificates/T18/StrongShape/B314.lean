import T18.StrongShape.B310

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5147 leaf positions. -/
theorem part492_ok : Verified part492 (below (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23) :=
  Verified.batch (n := 2578) (t := part492Word) (b := (below (below (above (below (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) 67 23) 105 23) 17 23)) (by decide +kernel)
theorem part447_ok : Verified part447 (above (below (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22) 17 23) :=
  Verified.batch (n := 2569) (t := part447Word) (b := (above (below (above (below (above (below (above (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 20 22) 108 23) 141 23) 136 23) 66 22) 17 23)) (by decide +kernel)

end
end Thomson18.Strong
