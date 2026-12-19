import T18.StrongShape.B327

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4580 leaf positions. -/
theorem part530_ok : Verified part530 (above (below (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22) 67 22) :=
  Verified.batch (n := 2290) (t := part530Word) (b := (above (below (below (below (below (above (above (below (below (below (above (below full 108 10) 131 22) 20 22) 75 22) 62 22) 22 22) 17 23) 45 8) 105 22) 117 23) 4 22) 67 22)) (by decide +kernel)
theorem part375_ok : Verified part375 (above (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22) :=
  Verified.batch (n := 2290) (t := part375Word) (b := (above (above (below (below (below (below (below (below full 129 9) 123 10) 3 22) 103 22) 138 22) 69 22) 82 22) 98 22)) (by decide +kernel)

end
end Thomson18.Strong
