import T18.StrongShape.B306

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5312 leaf positions. -/
theorem part497_ok : Verified part497 (above (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22) :=
  Verified.batch (n := 2664) (t := part497Word) (b := (above (below (above (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) 75 22)) (by decide +kernel)
theorem part342_ok : Verified part342 (below (below (above (below (below full 108 11) 20 12) 87 22) 93 22) 131 22) :=
  Verified.batch (n := 2648) (t := part342Word) (b := (below (below (above (below (below full 108 11) 20 12) 87 22) 93 22) 131 22)) (by decide +kernel)

end
end Thomson18.Strong
