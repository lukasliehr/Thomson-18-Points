import T18.StrongShape.B318

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4883 leaf positions. -/
theorem part542_ok : Verified part542 (below (below (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23) 17 22) :=
  Verified.batch (n := 2445) (t := part542Word) (b := (below (below (below (below (above (above (above (below full 108 10) 131 22) 20 22) 80 22) 22 22) 105 23) 117 23) 17 22)) (by decide +kernel)
theorem part689_ok : Verified part689 (above (below full 7 9) 88 8) :=
  Verified.batch (n := 2438) (t := part689Word) (b := (above (below full 7 9) 88 8)) (by decide +kernel)

end
end Thomson18.Strong
