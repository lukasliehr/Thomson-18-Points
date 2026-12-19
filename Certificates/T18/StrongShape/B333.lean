import T18.StrongShape.B330

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4501 leaf positions. -/
theorem part340_ok : Verified part340 (above (below (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22) 22 22) :=
  Verified.batch (n := 2254) (t := part340Word) (b := (above (below (above (above (below (below (below full 108 11) 20 12) 87 22) 117 22) 131 22) 93 22) 22 22)) (by decide +kernel)
theorem part292_ok : Verified part292 (below (below (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8) 114 8) :=
  Verified.batch (n := 2247) (t := part292Word) (b := (below (below (below (above (below (below (below (below (below (below (below (below (below full 121 22) 88 9) 148 9) 151 8) 123 8) 74 24) 67 23) 53 22) 52 22) 60 8) 41 24) 141 8) 114 8)) (by decide +kernel)

end
end Thomson18.Strong
