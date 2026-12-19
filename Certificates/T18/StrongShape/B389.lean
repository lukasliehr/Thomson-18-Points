import T18.StrongShape.B386

namespace Thomson18.Strong
noncomputable section
open Thomson18.Tree
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000

/- 4583 leaf positions. -/
theorem part761_ok : Verified part761 (above (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8) :=
  Verified.batch (n := 1147) (t := part761Word) (b := (above (below (below (below (below (below full 92 11) 117 10) 48 9) 94 22) 60 8) 9 8)) (by decide +kernel)
theorem part7_ok : Verified part7 (above (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22) :=
  Verified.batch (n := 1147) (t := part7Word) (b := (above (above (below (above (above (below (below full 75 22) 87 11) 117 22) 122 22) 115 9) 131 22) 39 22)) (by decide +kernel)
theorem part673_ok : Verified part673 (above (above (above (below full 122 12) 39 22) 136 22) 115 8) :=
  Verified.batch (n := 1145) (t := part673Word) (b := (above (above (above (below full 122 12) 39 22) 136 22) 115 8)) (by decide +kernel)
theorem part481_ok : Verified part481 (above (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22) :=
  Verified.batch (n := 1144) (t := part481Word) (b := (above (below (below (below (below full 108 10) 131 22) 20 22) 117 23) 62 22)) (by decide +kernel)

end
end Thomson18.Strong
