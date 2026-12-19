import T18.StrongShape.B307

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5273 leaf positions. -/
theorem part879_ok : Verified part879 (above (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22) :=
  Verified.batch (n := 2643) (t := part879Word) (b := (above (below (above (above (below (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 144 23) 69 8) 4 22)) (by decide +kernel)
theorem part433_ok : Verified part433 (above (above (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23) 136 23) :=
  Verified.batch (n := 2630) (t := part433Word) (b := (above (above (below (below (above (below (below (below (below (below (below full 98 10) 44 9) 87 9) 75 22) 28 9) 123 22) 66 23) 20 22) 141 23) 108 23) 136 23)) (by decide +kernel)

end
end Thomson18.Strong
