import T18.StrongShape.B301

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5460 leaf positions. -/
theorem part164_ok : Verified part164 (above (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23) :=
  Verified.batch (n := 2732) (t := part164Word) (b := (above (below (below (above (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 37 23) 4 23)) (by decide +kernel)
theorem part590_ok : Verified part590 (below (above (below (below full 122 10) 69 10) 39 22) 136 22) :=
  Verified.batch (n := 2728) (t := part590Word) (b := (below (above (below (below full 122 10) 69 10) 39 22) 136 22)) (by decide +kernel)

end
end Thomson18.Strong
