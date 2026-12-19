import T18.StrongShape.B329

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4525 leaf positions. -/
theorem part894_ok : Verified part894 (above (above (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 87 23) :=
  Verified.batch (n := 2269) (t := part894Word) (b := (above (above (below (above (below (below (below (above (below full 80 9) 122 22) 69 9) 39 22) 75 22) 144 22) 92 23) 117 23) 87 23)) (by decide +kernel)
theorem part461_ok : Verified part461 (above (below (below full 98 10) 44 9) 87 9) :=
  Verified.batch (n := 2256) (t := part461Word) (b := (above (below (below full 98 10) 44 9) 87 9)) (by decide +kernel)

end
end Thomson18.Strong
