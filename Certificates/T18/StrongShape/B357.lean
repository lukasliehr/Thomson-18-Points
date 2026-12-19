import T18.StrongShape.B354

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5642 leaf positions. -/
theorem part222_ok : Verified part222 (below (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22) :=
  Verified.batch (n := 1905) (t := part222Word) (b := (below (below (below (below (below (below full 108 9) 131 9) 20 22) 75 22) 117 22) 22 22)) (by decide +kernel)
theorem part540_ok : Verified part540 (above (below (above (below full 108 10) 131 22) 20 22) 75 22) :=
  Verified.batch (n := 1875) (t := part540Word) (b := (above (below (above (below full 108 10) 131 22) 20 22) 75 22)) (by decide +kernel)
theorem part127_ok : Verified part127 (above (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22) :=
  Verified.batch (n := 1862) (t := part127Word) (b := (above (below (below (above (above (below (below (below (below (below full 117 11) 92 10) 94 22) 39 23) 126 9) 113 23) 37 23) 48 23) 4 23) 33 22)) (by decide +kernel)

end
end Thomson18.Strong
