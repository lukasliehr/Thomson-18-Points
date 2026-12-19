import T18.StrongShape.B370

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4479 leaf positions. -/
theorem part38_ok : Verified part38 (above (above (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 152 23) :=
  Verified.batch (n := 1509) (t := part38Word) (b := (above (above (below (above (below (below full 17 12) 21 22) 19 22) 48 22) 150 23) 152 23)) (by decide +kernel)
theorem part592_ok : Verified part592 (above (below (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22) 92 22) :=
  Verified.batch (n := 1486) (t := part592Word) (b := (above (below (below (above (above (below (below full 122 10) 69 10) 39 22) 136 22) 80 8) 38 22) 92 22)) (by decide +kernel)
theorem part181_ok : Verified part181 (above (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22) :=
  Verified.batch (n := 1484) (t := part181Word) (b := (above (below (below (below (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 126 9) 1 22)) (by decide +kernel)

end
end Thomson18.Strong
