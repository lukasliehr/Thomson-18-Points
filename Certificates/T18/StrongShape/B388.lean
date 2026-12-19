import T18.StrongShape.B385

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4668 leaf positions. -/
theorem part180_ok : Verified part180 (above (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22) :=
  Verified.batch (n := 1183) (t := part180Word) (b := (above (below (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) 143 22)) (by decide +kernel)
theorem part576_ok : Verified part576 (above (below full 149 9) 9 9) :=
  Verified.batch (n := 1170) (t := part576Word) (b := (above (below full 149 9) 9 9)) (by decide +kernel)
theorem part387_ok : Verified part387 (above (below (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 138 22) :=
  Verified.batch (n := 1168) (t := part387Word) (b := (above (below (below (below (above (above (below (below (below full 129 9) 123 10) 3 22) 103 22) 105 22) 0 23) 69 22) 82 23) 138 22)) (by decide +kernel)
theorem part883_ok : Verified part883 (above (above (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 4 22) :=
  Verified.batch (n := 1147) (t := part883Word) (b := (above (above (above (above (below (below full 80 9) 122 22) 39 22) 75 22) 17 22) 4 22)) (by decide +kernel)

end
end Thomson18.Strong
