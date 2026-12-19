import T18.StrongShape.B358

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 5320 leaf positions. -/
theorem part914_ok : Verified part914 (above (above (below full 80 9) 122 22) 69 9) :=
  Verified.batch (n := 1796) (t := part914Word) (b := (above (above (below full 80 9) 122 22) 69 9)) (by decide +kernel)
theorem part806_ok : Verified part806 (above (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22) :=
  Verified.batch (n := 1779) (t := part806Word) (b := (above (below (above (below (above (below (below (below (below (below full 87 9) 75 22) 4 23) 38 23) 115 13) 80 22) 29 8) 113 22) 136 9) 62 22)) (by decide +kernel)
theorem part195_ok : Verified part195 (below (above (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 37 23) :=
  Verified.batch (n := 1745) (t := part195Word) (b := (below (above (above (above (below (below full 117 11) 92 10) 94 22) 39 23) 113 23) 37 23)) (by decide +kernel)

end
end Thomson18.Strong
